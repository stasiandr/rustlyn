//! `GenHost` sidecar process management, NDJSON RPC client, `.stamp` caching,
//! debounced incremental `updateFiles`, and idle auto-unload.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crossbeam_channel::{Receiver, RecvTimeoutError, Sender};
use rustlyn_ide::generated_code::{self, AssemblyInputs, STAMP_FILE};
use serde::{Deserialize, Serialize};

use crate::docs::OpenDocs;
use crate::uri::path_lookup_key;
use crate::{log_debug, log_info, log_warn};

/// Debounce window for coalescing `didSave` / `didChangeWatchedFiles` before invoking `genhost`.
const GENHOST_DEBOUNCE: Duration = Duration::from_millis(300);
/// Default idle timeout before unloading `rustlyn-genhost` (reclaiming 100% of sidecar RAM).
pub const DEFAULT_IDLE_TIMEOUT: Duration = Duration::from_secs(300);
/// Maximum number of assemblies kept resident in `rustlyn-genhost` at once.
const MAX_RESIDENT_ASSEMBLIES: usize = 4;

/// How to launch `rustlyn-genhost`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenHostLaunch {
    /// Native AppHost executable (`rustlyn-genhost.exe` / `rustlyn-genhost`).
    Executable(PathBuf),
    /// Managed DLL executed via `dotnet <dll>`.
    DotnetDll(PathBuf),
}

/// Discovers `rustlyn-genhost` binary using the priority order:
/// 1. Explicit `--genhost <path>`
/// 2. `RUSTLYN_GENHOST` environment variable
/// 3. Beside `current_exe()` (`genhost/rustlyn-genhost[.exe|.dll]`, or dev build output)
#[must_use]
pub fn discover_genhost_binary(explicit: Option<&Path>) -> Option<GenHostLaunch> {
    if let Some(path) = explicit {
        return classify_launch_path(path);
    }
    if let Some(env_path) = std::env::var_os("RUSTLYN_GENHOST").filter(|v| !v.is_empty())
        && let Some(found) = classify_launch_path(Path::new(&env_path))
    {
        return Some(found);
    }
    let exe = std::env::current_exe().ok()?;
    let exe_dir = exe.parent()?;

    let candidates = [
        exe_dir.join("genhost").join(exe_name()),
        exe_dir.join("genhost").join("rustlyn-genhost.dll"),
        exe_dir.join(exe_name()),
        exe_dir.join("rustlyn-genhost.dll"),
    ];
    for candidate in &candidates {
        if let Some(found) = classify_launch_path(candidate) {
            return Some(found);
        }
    }

    // Development fallback (for `cargo test` / `cargo run` inside the repo):
    // walk up ancestors looking for `tools/genhost/bin/{Release,Debug}/net8.0/rustlyn-genhost`.
    let mut ancestor = Some(exe_dir);
    for _ in 0..5 {
        let Some(dir) = ancestor else { break };
        for cfg in ["Release", "Debug"] {
            let base = dir
                .join("tools")
                .join("genhost")
                .join("bin")
                .join(cfg)
                .join("net8.0");
            for name in [exe_name(), "rustlyn-genhost.dll"] {
                let candidate = base.join(name);
                if let Some(found) = classify_launch_path(&candidate) {
                    return Some(found);
                }
            }
        }
        ancestor = dir.parent();
    }

    None
}

const fn exe_name() -> &'static str {
    if cfg!(windows) {
        "rustlyn-genhost.exe"
    } else {
        "rustlyn-genhost"
    }
}

fn classify_launch_path(path: &Path) -> Option<GenHostLaunch> {
    if !path.is_file() {
        return None;
    }
    if path
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("dll"))
    {
        Some(GenHostLaunch::DotnetDll(path.to_path_buf()))
    } else {
        Some(GenHostLaunch::Executable(path.to_path_buf()))
    }
}

// MARK: - NDJSON Protocol

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct LoadAssemblyReq<'a> {
    id: i64,
    cmd: &'static str,
    assembly: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    lang_version: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    nullable: Option<&'a str>,
    defines: &'a [String],
    sources: Vec<String>,
    references: Vec<String>,
    analyzers: Vec<String>,
    additional_files: Vec<String>,
    analyzer_config_files: Vec<String>,
    output_dir: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ChangedFileDto {
    path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    text: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct UpdateFilesReq<'a> {
    id: i64,
    cmd: &'static str,
    assembly: &'a str,
    changed: Vec<ChangedFileDto>,
    removed: Vec<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct UnloadAssemblyReq<'a> {
    id: i64,
    cmd: &'static str,
    assembly: &'a str,
}

#[derive(Serialize)]
struct ShutdownReq {
    id: i64,
    cmd: &'static str,
}

/// Deserialized NDJSON response from `rustlyn-genhost`.
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GenHostResponse {
    pub id: i64,
    pub ok: bool,
    pub error: Option<String>,
    #[serde(default)]
    pub generated_count: usize,
    #[serde(default)]
    pub changed: bool,
    #[serde(default)]
    pub changed_files: Vec<String>,
    #[serde(default)]
    pub removed_files: Vec<String>,
    #[serde(default)]
    pub elapsed_ms: u64,
    #[serde(default)]
    pub warnings: Vec<String>,
}

/// Live `rustlyn-genhost` child process speaking NDJSON over stdin/stdout.
#[derive(Debug)]
pub struct GenHostClient {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: i64,
}

impl GenHostClient {
    /// Spawns a new `rustlyn-genhost` process monitored by `--parent-pid`.
    ///
    /// # Errors
    ///
    /// Returns an error string if the process cannot be spawned.
    pub fn spawn(launch: &GenHostLaunch) -> Result<Self, String> {
        let pid = std::process::id().to_string();
        let mut command = match launch {
            GenHostLaunch::Executable(exe) => {
                let mut c = Command::new(exe);
                c.args(["--parent-pid", &pid]);
                c
            }
            GenHostLaunch::DotnetDll(dll) => {
                let mut c = Command::new("dotnet");
                c.arg(dll).args(["--parent-pid", &pid]);
                c
            }
        };

        // Never leak anything onto LSP's stdout; forward stderr to LSP's stderr.
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());

        #[cfg(windows)]
        {
            use std::os::windows::process::CommandExt as _;
            const CREATE_NO_WINDOW: u32 = 0x0800_0000;
            command.creation_flags(CREATE_NO_WINDOW);
        }

        let mut child = command
            .spawn()
            .map_err(|e| format!("failed to spawn rustlyn-genhost ({launch:?}): {e}"))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "rustlyn-genhost stdin unavailable".to_owned())?;
        let stdout = BufReader::new(
            child
                .stdout
                .take()
                .ok_or_else(|| "rustlyn-genhost stdout unavailable".to_owned())?,
        );
        Ok(Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        })
    }

    fn next_id(&mut self) -> i64 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn send_and_recv<T: Serialize>(&mut self, req: &T) -> Result<GenHostResponse, String> {
        let json = serde_json::to_string(req).map_err(|e| e.to_string())?;
        self.stdin
            .write_all(json.as_bytes())
            .and_then(|()| self.stdin.write_all(b"\n"))
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("genhost write failed: {e}"))?;

        let mut line = String::new();
        let n = self
            .stdout
            .read_line(&mut line)
            .map_err(|e| format!("genhost read failed: {e}"))?;
        if n == 0 {
            return Err("rustlyn-genhost closed stdout unexpectedly".to_owned());
        }
        serde_json::from_str::<GenHostResponse>(&line)
            .map_err(|e| format!("invalid JSON from rustlyn-genhost: {e}"))
    }

    /// Runs `loadAssembly` for `spec`, writing `.g.cs` outputs into `output_dir`.
    ///
    /// # Errors
    ///
    /// Fails on transport or JSON errors.
    pub fn load_assembly(
        &mut self,
        spec: &AssemblyInputs,
        output_dir: &Path,
    ) -> Result<GenHostResponse, String> {
        let id = self.next_id();
        let to_strings = |paths: &[PathBuf]| -> Vec<String> {
            paths
                .iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect()
        };
        let req = LoadAssemblyReq {
            id,
            cmd: "loadAssembly",
            assembly: &spec.name,
            lang_version: spec.lang_version.as_deref(),
            nullable: spec.nullable.as_deref(),
            defines: &spec.defines,
            sources: to_strings(&spec.sources),
            references: to_strings(&spec.references),
            analyzers: to_strings(&spec.analyzers),
            additional_files: to_strings(&spec.additional_files),
            analyzer_config_files: to_strings(&spec.analyzer_config_files),
            output_dir: output_dir.to_string_lossy().into_owned(),
        };
        self.send_and_recv(&req)
    }

    /// Runs incremental `updateFiles` on an already-loaded assembly.
    ///
    /// # Errors
    ///
    /// Fails on transport or JSON errors.
    pub fn update_files(
        &mut self,
        assembly: &str,
        changed: Vec<(PathBuf, Option<String>)>,
        removed: Vec<PathBuf>,
    ) -> Result<GenHostResponse, String> {
        let id = self.next_id();
        let req = UpdateFilesReq {
            id,
            cmd: "updateFiles",
            assembly,
            changed: changed
                .into_iter()
                .map(|(p, text)| ChangedFileDto {
                    path: p.to_string_lossy().into_owned(),
                    text,
                })
                .collect(),
            removed: removed
                .into_iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect(),
        };
        self.send_and_recv(&req)
    }

    /// Unloads an assembly from `rustlyn-genhost`, freeing its compilation and ALC.
    ///
    /// # Errors
    ///
    /// Fails on transport or JSON errors.
    pub fn unload_assembly(&mut self, assembly: &str) -> Result<GenHostResponse, String> {
        let id = self.next_id();
        let req = UnloadAssemblyReq {
            id,
            cmd: "unloadAssembly",
            assembly,
        };
        self.send_and_recv(&req)
    }

    /// Cleanly shuts down the sidecar process.
    pub fn shutdown(mut self) {
        let id = self.next_id();
        let _ = self.send_and_recv(&ShutdownReq {
            id,
            cmd: "shutdown",
        });
        let _ = self.child.wait();
    }
}

impl Drop for GenHostClient {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

// MARK: - Supervisor

/// Commands accepted by the background `GenHostSupervisor` thread.
#[derive(Debug)]
pub enum GenHostCommand {
    StartupCheck,
    FileOpened(PathBuf),
    FilesChanged {
        paths: Vec<PathBuf>,
        config_changed: bool,
    },
    Shutdown,
}

/// Handle held by Lane 0 to communicate with the background `GenHostSupervisor`.
pub struct GenHostHandle {
    tx: Sender<GenHostCommand>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl std::fmt::Debug for GenHostHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GenHostHandle").finish_non_exhaustive()
    }
}

impl GenHostHandle {
    /// Spawns the `GenHost` supervisor thread if `rustlyn-genhost` is available.
    ///
    /// Returns `None` (with a single `INFO` log) if no `rustlyn-genhost` binary
    /// is found, allowing graceful fallback to `Morpeh::default()`.
    pub fn start<F>(
        workspace_root: PathBuf,
        gen_cache_dir: PathBuf,
        explicit_genhost: Option<&Path>,
        idle_timeout: Duration,
        docs: Option<Arc<OpenDocs>>,
        on_generated_changed: F,
    ) -> Option<Self>
    where
        F: Fn() + Send + 'static,
    {
        let Some(launch) = discover_genhost_binary(explicit_genhost) else {
            log_info!(
                "rustlyn-genhost not found; using built-in Morpeh generator fallback (set --genhost or RUSTLYN_GENHOST to enable external Roslyn source generators)"
            );
            return None;
        };
        log_info!(
            "genhost configured ({launch:?}), output cache '{}'",
            gen_cache_dir.display()
        );

        let (tx, rx) = crossbeam_channel::unbounded();
        let handle = std::thread::Builder::new()
            .name("rustlyn-lsp-genhost".to_owned())
            .spawn(move || {
                let mut supervisor = SupervisorState {
                    workspace_root,
                    gen_cache_dir,
                    launch,
                    idle_timeout,
                    docs,
                    on_generated_changed: Box::new(on_generated_changed),
                    client: None,
                    last_used: None,
                    specs: HashMap::new(),
                    ordered_names: Vec::new(),
                    source_to_assembly: HashMap::new(),
                    resident: VecDeque::new(),
                    unavailable: false,
                };
                supervisor.run(rx);
            })
            .ok()?;

        Some(Self {
            tx,
            thread: Some(handle),
        })
    }

    /// Triggers the startup `.rustlyn-stamp` check for project assemblies
    /// (never spawns `genhost` if all project stamps are valid).
    pub fn startup_check(&self) {
        let _ = self.tx.send(GenHostCommand::StartupCheck);
    }

    /// Notifies the supervisor that the user opened a file (lazily generates
    /// Unity package assemblies on demand if the opened file belongs to one).
    pub fn notify_file_opened(&self, path: PathBuf) {
        let _ = self.tx.send(GenHostCommand::FileOpened(path));
    }

    /// Notifies the supervisor of saved or watched file changes.
    pub fn notify_files_changed(&self, paths: Vec<PathBuf>, config_changed: bool) {
        let _ = self.tx.send(GenHostCommand::FilesChanged {
            paths,
            config_changed,
        });
    }

    /// Signals the supervisor to stop without blocking the caller (used on LSP `shutdown`).
    pub fn signal_shutdown(&self) {
        let _ = self.tx.send(GenHostCommand::Shutdown);
    }

    /// Stops the supervisor, waiting for it no longer than `deadline`. A
    /// child left in the middle of a run ends by itself: what it reads its
    /// requests from closes with this process.
    pub fn shutdown_by(&mut self, deadline: Instant) {
        self.signal_shutdown();
        if let Some(handle) = self.thread.take() {
            crate::scheduler::join_by(handle, deadline);
        }
    }

    /// Stops the supervisor and shuts down any running `rustlyn-genhost` child.
    pub fn shutdown(&mut self) {
        let _ = self.tx.send(GenHostCommand::Shutdown);
        if let Some(handle) = self.thread.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for GenHostHandle {
    fn drop(&mut self) {
        self.shutdown();
    }
}

struct SupervisorState {
    workspace_root: PathBuf,
    gen_cache_dir: PathBuf,
    launch: GenHostLaunch,
    idle_timeout: Duration,
    docs: Option<Arc<OpenDocs>>,
    on_generated_changed: Box<dyn Fn() + Send>,
    client: Option<GenHostClient>,
    last_used: Option<Instant>,
    specs: HashMap<String, AssemblyInputs>,
    ordered_names: Vec<String>,
    source_to_assembly: HashMap<String, String>,
    resident: VecDeque<String>,
    unavailable: bool,
}

impl SupervisorState {
    fn run(&mut self, rx: Receiver<GenHostCommand>) {
        let mut pending: VecDeque<GenHostCommand> = VecDeque::new();
        loop {
            let cmd = if let Some(queued) = pending.pop_front() {
                Some(queued)
            } else if self.client.is_some()
                && let Some(last) = self.last_used
            {
                let elapsed = last.elapsed();
                if elapsed >= self.idle_timeout {
                    self.unload_idle();
                    continue;
                }
                match rx.recv_timeout(self.idle_timeout - elapsed) {
                    Ok(cmd) => Some(cmd),
                    Err(RecvTimeoutError::Timeout) => {
                        self.unload_idle();
                        continue;
                    }
                    Err(RecvTimeoutError::Disconnected) => None,
                }
            } else {
                rx.recv().ok()
            };

            let Some(cmd) = cmd else {
                self.stop_client();
                break;
            };

            match cmd {
                GenHostCommand::Shutdown => {
                    self.stop_client();
                    break;
                }
                GenHostCommand::StartupCheck => {
                    if self.handle_startup_check(&rx, &mut pending) {
                        break;
                    }
                }
                GenHostCommand::FileOpened(path) => {
                    self.handle_file_opened(path);
                }
                GenHostCommand::FilesChanged {
                    mut paths,
                    mut config_changed,
                } => {
                    // Coalesce bursty save / watcher events over 300 ms.
                    let mut shutting_down = false;
                    let mut opened_during_debounce = Vec::new();
                    loop {
                        match rx.recv_timeout(GENHOST_DEBOUNCE) {
                            Ok(GenHostCommand::FilesChanged {
                                paths: more,
                                config_changed: more_cfg,
                            }) => {
                                paths.extend(more);
                                config_changed |= more_cfg;
                            }
                            Ok(GenHostCommand::FileOpened(p)) => {
                                opened_during_debounce.push(p);
                            }
                            Ok(GenHostCommand::StartupCheck) => {}
                            Ok(GenHostCommand::Shutdown) => {
                                shutting_down = true;
                                break;
                            }
                            Err(RecvTimeoutError::Timeout) => break,
                            Err(RecvTimeoutError::Disconnected) => {
                                shutting_down = true;
                                break;
                            }
                        }
                    }
                    if shutting_down {
                        self.stop_client();
                        break;
                    }
                    self.handle_files_changed(paths, config_changed);
                    for p in opened_during_debounce {
                        self.handle_file_opened(p);
                    }
                }
            }
        }
    }

    fn reload_specs(&mut self) {
        let discovered = generated_code::assemblies(&self.workspace_root);
        self.specs.clear();
        self.ordered_names.clear();
        self.source_to_assembly.clear();
        for spec in discovered {
            let name = spec.name.clone();
            for project in &spec.unbuilt {
                log_warn!(
                    "'{name}' takes a source generator from '{}', which is not built: its code is missing until it is",
                    project.display()
                );
            }
            if spec.analyzers.is_empty() {
                continue;
            }
            for src in &spec.sources {
                self.source_to_assembly
                    .insert(path_lookup_key(src), name.clone());
            }
            self.ordered_names.push(name.clone());
            self.specs.insert(name, spec);
        }
    }

    fn handle_startup_check(
        &mut self,
        rx: &Receiver<GenHostCommand>,
        pending: &mut VecDeque<GenHostCommand>,
    ) -> bool {
        if self.unavailable {
            return false;
        }
        self.reload_specs();
        if self.ordered_names.is_empty() {
            log_debug!("no assemblies with analyzers discovered for genhost");
            return false;
        }

        let mut project_total = 0usize;
        let mut package_total = 0usize;
        let mut asked: Vec<&AssemblyInputs> = Vec::new();
        for name in &self.ordered_names {
            let Some(spec) = self.specs.get(name) else {
                continue;
            };
            // On cold startup, skip Unity package assemblies (`priority >= 2`,
            // e.g. `Library/PackageCache`); they are generated lazily on `didOpen`.
            if spec.priority >= 2 {
                package_total += 1;
                continue;
            }
            project_total += 1;
            asked.push(spec);
        }
        let stamps = generated_code::stamps(&self.workspace_root, &asked);
        let stale: Vec<(String, String)> = asked
            .iter()
            .map(|spec| spec.name.clone())
            .zip(stamps)
            .filter(|(name, stamp)| !stamp_matches(&self.stamp_path(name), stamp))
            .collect();

        if stale.is_empty() {
            log_info!(
                "all {project_total} project generator stamps fresh (deferring {package_total} package assemblies); skipping rustlyn-genhost launch"
            );
            return false;
        }

        log_info!(
            "running rustlyn-genhost for {}/{project_total} stale project assemblies (deferring {package_total} package assemblies until opened)",
            stale.len()
        );

        let mut pending_notify = false;
        let mut last_priority: Option<u8> = None;

        for (name, stamp) in stale {
            // Drain queued commands without dropping `FileOpened` / `FilesChanged`
            // arriving during cold batch generation.
            if drain_commands_unless_shutdown(rx, pending) {
                self.stop_client();
                return true;
            }
            let Some(spec) = self.specs.get(&name).cloned() else {
                continue;
            };

            // Flush IDE refresh at priority boundaries (so `Assembly-CSharp` becomes
            // live immediately before package assemblies finish).
            if let Some(prev_prio) = last_priority
                && spec.priority > prev_prio
                && pending_notify
            {
                (self.on_generated_changed)();
                pending_notify = false;
            }
            last_priority = Some(spec.priority);

            match self.run_load_assembly(&spec, &stamp) {
                Ok(changed) => {
                    if changed {
                        if spec.priority == 0 {
                            (self.on_generated_changed)();
                            pending_notify = false;
                        } else {
                            pending_notify = true;
                        }
                    }
                    // Keep priority 0 (`Assembly-CSharp*`) resident; evict older/package assemblies.
                    self.enforce_resident_limit();
                }
                Err(err) => {
                    log_warn!("genhost loadAssembly('{}') failed: {err}", spec.name);
                    if self.unavailable {
                        break;
                    }
                }
            }
        }

        if pending_notify {
            (self.on_generated_changed)();
        }
        false
    }

    /// Lazily runs `loadAssembly` for a Unity package assembly (`priority >= 2`)
    /// when the user opens a file belonging to it and its stamp is missing/stale.
    fn handle_file_opened(&mut self, path: PathBuf) {
        if self.unavailable || self.specs.is_empty() {
            return;
        }
        let key = path_lookup_key(&path);
        let Some(assembly_name) = self.source_to_assembly.get(&key).cloned() else {
            return;
        };
        let Some(spec) = self.specs.get(&assembly_name).cloned() else {
            return;
        };
        if spec.priority < 2 {
            // Project assemblies are already handled on startup.
            return;
        }
        let stamp = self.stamp_of(&spec);
        if stamp_matches(&self.stamp_path(&assembly_name), &stamp) {
            return;
        }
        log_info!("lazily running rustlyn-genhost for opened package assembly '{assembly_name}'");
        match self.run_load_assembly(&spec, &stamp) {
            Ok(changed) => {
                self.enforce_resident_limit();
                if changed {
                    (self.on_generated_changed)();
                }
            }
            Err(err) => {
                log_warn!("genhost lazy loadAssembly('{assembly_name}') failed: {err}");
            }
        }
    }

    fn handle_files_changed(&mut self, paths: Vec<PathBuf>, config_changed: bool) {
        if self.unavailable {
            return;
        }
        if config_changed || self.specs.is_empty() {
            let prev_names: HashSet<String> = self.specs.keys().cloned().collect();
            self.reload_specs();
            let mut any_changed = false;

            // Unload removed assemblies if currently resident.
            for old_name in prev_names {
                if !self.specs.contains_key(&old_name) {
                    self.unload_resident(&old_name);
                }
            }

            let names = self.ordered_names.clone();
            for name in names {
                let Some(spec) = self.specs.get(&name).cloned() else {
                    continue;
                };
                // Skip deferred package assemblies unless already generated or resident.
                if spec.priority >= 2
                    && !self.resident.iter().any(|n| n == &name)
                    && !self.stamp_path(&name).is_file()
                {
                    continue;
                }
                let stamp = self.stamp_of(&spec);
                if stamp_matches(&self.stamp_path(&name), &stamp) {
                    continue;
                }
                self.unload_resident(&name);
                match self.run_load_assembly(&spec, &stamp) {
                    Ok(changed) => {
                        any_changed |= changed;
                        self.enforce_resident_limit();
                    }
                    Err(err) => {
                        log_warn!("genhost reload('{}') failed: {err}", spec.name);
                        if self.unavailable {
                            break;
                        }
                    }
                }
            }
            if any_changed {
                (self.on_generated_changed)();
            }
            return;
        }

        // A script of Unity's written since is found where the folders of the
        // assemblies are read again.
        let is_new = |path: &PathBuf| {
            path.extension()
                .is_some_and(|end| end.eq_ignore_ascii_case("cs"))
                && !self.source_to_assembly.contains_key(&path_lookup_key(path))
        };
        if self.specs.values().any(|spec| {
            spec.described_by
                .extension()
                .is_some_and(|end| end == "rsp")
        }) && paths.iter().any(is_new)
        {
            self.reload_specs();
        }

        // Map changed `.cs` paths to their owning assemblies, registering newly
        // created `.cs` files that belong to SDK `.csproj` projects.
        let mut by_assembly: HashMap<String, Vec<PathBuf>> = HashMap::new();
        for path in paths {
            let key = path_lookup_key(&path);
            let asm = if let Some(existing) = self.source_to_assembly.get(&key) {
                Some(existing.clone())
            } else {
                self.register_new_sdk_source(&path, &key)
            };
            if let Some(asm) = asm {
                by_assembly.entry(asm).or_default().push(path);
            }
        }
        if by_assembly.is_empty() {
            return;
        }

        let mut any_changed = false;
        for (assembly, touched) in by_assembly {
            let Some(spec) = self.specs.get(&assembly).cloned() else {
                continue;
            };
            let stamp = self.stamp_of(&spec);
            let is_resident = self.resident.iter().any(|n| n == &assembly);

            let res = if is_resident {
                self.run_update_files(&assembly, &touched, &stamp)
            } else {
                self.run_load_assembly(&spec, &stamp)
            };

            match res {
                Ok(changed) => {
                    any_changed |= changed;
                    self.enforce_resident_limit();
                }
                Err(err) => {
                    log_warn!("genhost incremental update for '{assembly}' failed: {err}");
                    if self.unavailable {
                        break;
                    }
                }
            }
        }

        if any_changed {
            (self.on_generated_changed)();
        }
    }

    fn ensure_client(&mut self) -> Result<&mut GenHostClient, String> {
        if self.client.is_none() {
            match GenHostClient::spawn(&self.launch) {
                Ok(client) => {
                    log_info!("spawned rustlyn-genhost sidecar");
                    self.client = Some(client);
                    self.resident.clear();
                }
                Err(err) => {
                    log_info!(
                        "rustlyn-genhost could not start ({err}); falling back to built-in Morpeh generator"
                    );
                    self.unavailable = true;
                    return Err(err);
                }
            }
        }
        self.last_used = Some(Instant::now());
        Ok(self.client.as_mut().expect("client just initialized"))
    }

    fn run_load_assembly(&mut self, spec: &AssemblyInputs, stamp: &str) -> Result<bool, String> {
        let output_dir = self.assembly_output_dir(&spec.name);
        // Code without a stamp is not whole: the old one goes before anything
        // is written, the new one comes when everything is.
        let _ = std::fs::remove_file(self.stamp_path(&spec.name));
        let resp = match self.ensure_client()?.load_assembly(spec, &output_dir) {
            Ok(resp) => resp,
            Err(err) => {
                // Process crashed or closed pipe: reset client once.
                self.client = None;
                self.resident.clear();
                return Err(err);
            }
        };
        self.last_used = Some(Instant::now());

        if !resp.ok {
            return Err(resp
                .error
                .unwrap_or_else(|| "unknown genhost error".to_owned()));
        }
        for warn in &resp.warnings {
            log_warn!("genhost [{}]: {warn}", spec.name);
        }
        log_info!(
            "genhost loadAssembly '{}': {} generated, changed={} ({} written, {} removed) in {} ms",
            spec.name,
            resp.generated_count,
            resp.changed,
            resp.changed_files.len(),
            resp.removed_files.len(),
            resp.elapsed_ms
        );

        if !has_fatal_warning(&resp.warnings) {
            write_stamp(&self.stamp_path(&spec.name), stamp);
        } else {
            log_warn!(
                "skipping stamp write for '{}' due to generator/host warnings",
                spec.name
            );
        }
        if resp.generated_count > 0 {
            self.mark_resident(&spec.name);
        }
        Ok(resp.changed)
    }

    fn run_update_files(
        &mut self,
        assembly: &str,
        touched: &[PathBuf],
        stamp: &str,
    ) -> Result<bool, String> {
        let mut changed = Vec::new();
        let mut removed = Vec::new();
        let mut seen = HashSet::new();

        for path in touched {
            if !seen.insert(path_lookup_key(path)) {
                continue;
            }
            if path.is_file() {
                // Prefer disk contents on save; fall back to open doc text if needed.
                let text = std::fs::read_to_string(path).ok().or_else(|| {
                    self.docs
                        .as_ref()
                        .and_then(|docs| docs.get_by_path(path).map(|d| d.text.to_string()))
                });
                changed.push((path.clone(), text));
            } else {
                removed.push(path.clone());
            }
        }

        let _ = std::fs::remove_file(self.stamp_path(assembly));
        let resp = match self
            .ensure_client()?
            .update_files(assembly, changed, removed)
        {
            Ok(resp) => resp,
            Err(err) => {
                self.client = None;
                self.resident.clear();
                return Err(err);
            }
        };
        self.last_used = Some(Instant::now());

        if !resp.ok {
            return Err(resp
                .error
                .unwrap_or_else(|| "unknown genhost error".to_owned()));
        }
        for warn in &resp.warnings {
            log_warn!("genhost [{assembly}]: {warn}");
        }
        log_debug!(
            "genhost updateFiles '{assembly}': changed={} ({} written, {} removed) in {} ms",
            resp.changed,
            resp.changed_files.len(),
            resp.removed_files.len(),
            resp.elapsed_ms
        );

        if !has_fatal_warning(&resp.warnings) {
            write_stamp(&self.stamp_path(assembly), stamp);
        } else {
            log_warn!("skipping stamp write for '{assembly}' due to generator/host warnings");
        }
        self.mark_resident(assembly);
        Ok(resp.changed)
    }

    fn mark_resident(&mut self, assembly: &str) {
        self.resident.retain(|n| n != assembly);
        self.resident.push_back(assembly.to_owned());
    }

    fn unload_resident(&mut self, assembly: &str) {
        if !self.resident.iter().any(|n| n == assembly) {
            return;
        }
        self.resident.retain(|n| n != assembly);
        if let Some(client) = self.client.as_mut() {
            let _ = client.unload_assembly(assembly);
            self.last_used = Some(Instant::now());
        }
    }

    fn enforce_resident_limit(&mut self) {
        while self.resident.len() > MAX_RESIDENT_ASSEMBLIES {
            // Prefer evicting non-priority-0 assemblies first so `Assembly-CSharp` stays hot.
            let evict_idx = self
                .resident
                .iter()
                .position(|name| self.specs.get(name).is_none_or(|spec| spec.priority > 0))
                .unwrap_or(0);
            if let Some(evicted) = self.resident.remove(evict_idx)
                && let Some(client) = self.client.as_mut()
            {
                let _ = client.unload_assembly(&evicted);
            }
        }
    }

    fn unload_idle(&mut self) {
        if self.client.is_some() {
            log_info!(
                "rustlyn-genhost idle for {}s; unloading sidecar",
                self.idle_timeout.as_secs()
            );
            self.stop_client();
        }
    }

    fn stop_client(&mut self) {
        if let Some(client) = self.client.take() {
            client.shutdown();
        }
        self.resident.clear();
        self.last_used = None;
    }

    fn register_new_sdk_source(&mut self, path: &Path, key: &str) -> Option<String> {
        if !path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("cs"))
        {
            return None;
        }
        let mut best: Option<(usize, String, PathBuf)> = None;
        for (name, spec) in &self.specs {
            if !spec
                .described_by
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("csproj"))
            {
                continue;
            }
            let Some(proj_dir) = spec.described_by.parent() else {
                continue;
            };
            let proj_key = path_lookup_key(proj_dir);
            if !Path::new(key).starts_with(Path::new(&proj_key)) {
                continue;
            }
            let depth = proj_key.len();
            if best
                .as_ref()
                .is_none_or(|(best_len, _, _)| depth > *best_len)
            {
                best = Some((depth, name.clone(), PathBuf::from(proj_key)));
            }
        }
        let (_, assembly, proj_key) = best?;
        // Skip generated/build outputs inside the innermost project's `bin/` or `obj/`.
        if let Ok(rel) = Path::new(key).strip_prefix(&proj_key)
            && rel.components().next().is_some_and(|c| {
                let s = c.as_os_str().to_string_lossy();
                s.eq_ignore_ascii_case("bin") || s.eq_ignore_ascii_case("obj")
            })
        {
            return None;
        }
        if let Some(spec) = self.specs.get_mut(&assembly)
            && !spec.sources.iter().any(|s| path_lookup_key(s) == key)
        {
            spec.sources.push(path.to_path_buf());
        }
        self.source_to_assembly
            .insert(key.to_owned(), assembly.clone());
        Some(assembly)
    }

    fn assembly_output_dir(&self, assembly: &str) -> PathBuf {
        self.gen_cache_dir.join(assembly)
    }

    fn stamp_path(&self, assembly: &str) -> PathBuf {
        self.assembly_output_dir(assembly).join(STAMP_FILE)
    }

    fn stamp_of(&self, spec: &AssemblyInputs) -> String {
        generated_code::stamp(&self.workspace_root, spec)
    }
}

fn stamp_matches(path: &Path, expected: &str) -> bool {
    std::fs::read_to_string(path)
        .ok()
        .is_some_and(|actual| actual.trim() == expected)
}

fn write_stamp(path: &Path, stamp: &str) {
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let _ = std::fs::write(path, stamp);
}

fn drain_commands_unless_shutdown(
    rx: &Receiver<GenHostCommand>,
    pending: &mut VecDeque<GenHostCommand>,
) -> bool {
    while let Ok(cmd) = rx.try_recv() {
        if matches!(cmd, GenHostCommand::Shutdown) {
            return true;
        }
        pending.push_back(cmd);
    }
    false
}

fn has_fatal_warning(warnings: &[String]) -> bool {
    warnings
        .iter()
        .any(|w| w.contains(" threw ") || w.starts_with("failed to ") || w.starts_with("invalid "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drain_commands_preserves_queued_work_and_stops_on_shutdown() {
        let (tx, rx) = crossbeam_channel::unbounded();
        let mut pending = VecDeque::new();
        tx.send(GenHostCommand::FileOpened(PathBuf::from("A.cs")))
            .expect("send open");
        tx.send(GenHostCommand::FilesChanged {
            paths: vec![PathBuf::from("B.cs")],
            config_changed: false,
        })
        .expect("send change");

        assert!(!drain_commands_unless_shutdown(&rx, &mut pending));
        assert_eq!(pending.len(), 2);
        assert!(matches!(pending[0], GenHostCommand::FileOpened(_)));
        assert!(matches!(pending[1], GenHostCommand::FilesChanged { .. }));

        tx.send(GenHostCommand::FileOpened(PathBuf::from("C.cs")))
            .expect("send open 2");
        tx.send(GenHostCommand::Shutdown).expect("send shutdown");
        assert!(drain_commands_unless_shutdown(&rx, &mut pending));
    }

    #[test]
    fn has_fatal_warning_flags_generator_exceptions_and_load_errors() {
        assert!(!has_fatal_warning(&[]));
        assert!(has_fatal_warning(&[
            "generator 'MyGen' threw InvalidOperationException: boom".to_owned()
        ]));
        assert!(has_fatal_warning(&[
            "failed to load analyzer 'Foo.dll': bad image".to_owned()
        ]));
        assert!(has_fatal_warning(&[
            "invalid reference path 'x': illegal chars".to_owned()
        ]));
    }

    #[test]
    fn register_new_sdk_source_picks_innermost_csproj_and_skips_obj_bin() {
        let root = std::env::temp_dir().join(format!("rustlyn-genhost-sdk-{}", std::process::id()));
        let outer_proj = root.join("Outer.csproj");
        let inner_proj = root.join("Sub").join("Inner.csproj");
        let mut state = SupervisorState {
            workspace_root: root.clone(),
            gen_cache_dir: root.join("cache"),
            launch: GenHostLaunch::Executable(root.join("genhost.exe")),
            idle_timeout: DEFAULT_IDLE_TIMEOUT,
            docs: None,
            on_generated_changed: Box::new(|| {}),
            client: None,
            last_used: None,
            specs: HashMap::new(),
            ordered_names: Vec::new(),
            source_to_assembly: HashMap::new(),
            resident: VecDeque::new(),
            unavailable: false,
        };
        state.specs.insert(
            "Outer".to_owned(),
            AssemblyInputs {
                name: "Outer".to_owned(),
                described_by: outer_proj,
                priority: 1,
                ..AssemblyInputs::default()
            },
        );
        state.specs.insert(
            "Inner".to_owned(),
            AssemblyInputs {
                name: "Inner".to_owned(),
                described_by: inner_proj,
                priority: 1,
                ..AssemblyInputs::default()
            },
        );

        let new_inner = root.join("Sub").join("NewFile.cs");
        let key_inner = path_lookup_key(&new_inner);
        assert_eq!(
            state
                .register_new_sdk_source(&new_inner, &key_inner)
                .as_deref(),
            Some("Inner")
        );
        assert_eq!(
            state.source_to_assembly.get(&key_inner).map(String::as_str),
            Some("Inner")
        );

        let obj_file = root.join("Sub").join("obj").join("Generated.cs");
        let key_obj = path_lookup_key(&obj_file);
        assert_eq!(state.register_new_sdk_source(&obj_file, &key_obj), None);
    }
}
