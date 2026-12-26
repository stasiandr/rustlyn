//! 3-lane threading architecture with dedicated interactive & heavy pools:
//!
//! - Lane 0: Main event loop (owns `lsp_server::Connection`, never blocks).
//! - Lane 1a: Dedicated interactive worker pool (4 OS threads, 16 MB stack,
//!   listens ONLY on `interactive_rx`) so `definition`, `hover`, `completion`,
//!   `semanticTokens/*`, etc. can never starve behind background analysis.
//! - Lane 1b: Dedicated heavy/background worker pool (2 OS threads, 16 MB stack,
//!   `select_biased!` over `heavy_high_rx` and `heavy_low_rx`) so explicit
//!   user Find Usages (`partialResultToken`), hierarchies, and `workspace/symbol`
//!   always jump ahead of Code Vision `references` / `implementation` / `diagnostic`.
//! - Lane 2: Serialized background compiler/indexer (1 OS thread, 16 MB stack)
//!   handling warm snapshot loading, debounced incremental recompiles, deferred
//!   warm verification/reindexing, and debounced snapshot persistence.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::time::{Duration, Instant};

use crossbeam_channel::{Receiver, Sender, select, select_biased};
use lsp_server::{Connection, Message, Notification, Request, RequestId, Response};
use lsp_types::{
    DidChangeTextDocumentParams, DidChangeWatchedFilesParams, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, DidSaveTextDocumentParams, PublishDiagnosticsParams,
};
use serde_json::{Value, json};

use crate::caps::WATCH_PATTERNS;
use crate::genhost::{DEFAULT_IDLE_TIMEOUT, GenHostHandle};
use crate::handlers;
use crate::state::{CancelToken, RpcFailure, ServerState};
use crate::uri::is_virtual_uri;
use crate::workspace_scan::discover_cs_files;
use crate::{log_debug, log_error, log_info, log_warn};

/// Stack size for Lane 1 interactive/heavy workers and Lane 2 compiler thread.
const WORKER_STACK_BYTES: usize = 16 * 1024 * 1024;
/// Number of dedicated interactive worker threads (Lane 1a).
const INTERACTIVE_WORKERS: usize = 4;
/// Number of dedicated heavy/background worker threads (Lane 1b).
const HEAVY_WORKERS: usize = 2;
/// Coalescing debounce for `didSave` / `workspace/didChangeWatchedFiles`.
const RECOMPILE_DEBOUNCE: Duration = Duration::from_millis(250);
/// Idle debounce before persisting compilation snapshot to disk after a change.
const SNAPSHOT_SAVE_DEBOUNCE: Duration = Duration::from_secs(3);
/// Quiet window after a warm snapshot load so active tabs receive initial
/// `semanticTokens/range` and `diagnostics` on an uncontended CPU before
/// background freshness verification runs.
const WARM_VERIFY_DELAY: Duration = Duration::from_secs(3);
/// Low-urgency idle delay before running `session.reindex` after a warm start
/// or incremental save so `ProjectIndex` stays fresh without fighting startup
/// or adding latency to `Ctrl+S`.
const DEFERRED_REINDEX_DELAY: Duration = Duration::from_secs(12);
/// Push-diagnostics debounce after `didChange` for clients without pull diagnostics.
const PUSH_DIAG_DEBOUNCE: Duration = Duration::from_millis(250);

/// How long the threads may take to end once the client is gone. What a
/// thread is in the middle of on a large project — a compile, a snapshot of
/// hundreds of megabytes — takes many seconds, which an editor does not wait
/// before it kills the server; the process ending under it does no harm,
/// since every file is written beside its place and renamed into it.
const EXIT_GRACE: Duration = Duration::from_millis(500);

const PROGRESS_TOKEN: &str = "rustlyn/workspaceLoad";

/// Request scheduling lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lane {
    /// Dedicated interactive pool (4 threads, never touches background queues).
    Interactive,
    /// Heavy pool, high-priority queue (user Find Usages with `partialResultToken`,
    /// call/type hierarchies, `workspace/symbol`).
    HeavyHigh,
    /// Heavy pool, background queue (Code Vision `references` without
    /// `partialResultToken`, `diagnostic`, `implementation`, push diagnostics).
    HeavyLow,
}

fn classify_lane(method: &str, params: &Value) -> Lane {
    match method {
        "textDocument/references" => {
            if params
                .get("partialResultToken")
                .is_some_and(|v| !v.is_null())
            {
                Lane::HeavyHigh
            } else {
                Lane::HeavyLow
            }
        }
        "textDocument/diagnostic" | "textDocument/implementation" => Lane::HeavyLow,
        "textDocument/prepareCallHierarchy"
        | "callHierarchy/incomingCalls"
        | "callHierarchy/outgoingCalls"
        | "textDocument/prepareTypeHierarchy"
        | "typeHierarchy/supertypes"
        | "typeHierarchy/subtypes"
        | "workspace/symbol" => Lane::HeavyHigh,
        _ => Lane::Interactive,
    }
}

struct WorkerJob {
    request: Request,
    cancel: CancelToken,
}

enum HeavyJob {
    Request(WorkerJob),
    PushDiagnostics(Vec<String>),
}

/// Messages sent from Lane 1 / Lane 2 back to Lane 0 for ordered emission.
pub(crate) enum Outbound {
    Response(Response),
    Notification(Notification),
    ServerRequest { method: String, params: Value },
    CompileUpdated { compile_gen: u64 },
}

/// Commands sent from Lane 0 to Lane 2 (serialized background compiler).
enum CompileCommand {
    Startup,
    FilesChanged {
        rescan: bool,
        hint_path: Option<PathBuf>,
    },
    Shutdown,
}

/// Runs the Lane 0 main event loop after the LSP `initialize` / `initialized`
/// handshake has completed.
pub fn run_event_loop(
    connection: Connection,
    state: Arc<ServerState>,
    genhost_setup: Option<(PathBuf, Option<PathBuf>)>,
) {
    let (outbox_tx, outbox_rx) = crossbeam_channel::unbounded::<Outbound>();
    let (interactive_tx, interactive_rx) = crossbeam_channel::unbounded::<WorkerJob>();
    let (heavy_high_tx, heavy_high_rx) = crossbeam_channel::unbounded::<HeavyJob>();
    let (heavy_low_tx, heavy_low_rx) = crossbeam_channel::unbounded::<HeavyJob>();
    let (compile_tx, compile_rx) = crossbeam_channel::unbounded::<CompileCommand>();

    // Spawn Lane 1a: dedicated interactive worker pool (listens ONLY on `interactive_rx`).
    let mut worker_handles = Vec::with_capacity(INTERACTIVE_WORKERS + HEAVY_WORKERS);
    for idx in 0..INTERACTIVE_WORKERS {
        let state = state.clone();
        let interactive_rx = interactive_rx.clone();
        let outbox_tx = outbox_tx.clone();
        let handle = std::thread::Builder::new()
            .name(format!("rustlyn-lsp-interactive-{idx}"))
            .stack_size(WORKER_STACK_BYTES)
            .spawn(move || {
                interactive_worker_loop(&state, &interactive_rx, &outbox_tx);
            })
            .expect("spawn interactive worker thread");
        worker_handles.push(handle);
    }

    // Spawn Lane 1b: dedicated heavy/background worker pool (biased `heavy_high` > `heavy_low`).
    for idx in 0..HEAVY_WORKERS {
        let state = state.clone();
        let heavy_high_rx = heavy_high_rx.clone();
        let heavy_low_rx = heavy_low_rx.clone();
        let outbox_tx = outbox_tx.clone();
        let handle = std::thread::Builder::new()
            .name(format!("rustlyn-lsp-heavy-{idx}"))
            .stack_size(WORKER_STACK_BYTES)
            .spawn(move || {
                heavy_worker_loop(&state, &heavy_high_rx, &heavy_low_rx, &outbox_tx);
            })
            .expect("spawn heavy worker thread");
        worker_handles.push(handle);
    }

    // Spawn Lane 2: serialized background compiler / indexer.
    let compiler_state = state.clone();
    let compiler_outbox = outbox_tx.clone();
    let compiler_handle = std::thread::Builder::new()
        .name("rustlyn-lsp-compiler".to_owned())
        .stack_size(WORKER_STACK_BYTES)
        .spawn(move || {
            compiler_loop(&compiler_state, &compile_rx, &compiler_outbox);
        })
        .expect("spawn background compiler thread");

    let next_server_req_id = AtomicI32::new(1);
    let mut in_flight: HashMap<RequestId, CancelToken> = HashMap::new();
    let mut shutdown_requested = false;
    let mut pending_push_diags: HashSet<String> = HashSet::new();
    let mut next_push_at: Option<Instant> = None;

    // Register file watchers dynamically when the client supports it.
    if state.client_caps.did_change_watched_files_dynamic {
        send_watch_registration(&connection, &next_server_req_id);
    }

    // Start optional background Roslyn source-generator supervisor (never blocks startup).
    let mut genhost = genhost_setup.and_then(|(gen_cache_dir, explicit_genhost)| {
        let compile_tx = compile_tx.clone();
        GenHostHandle::start(
            state.paths.root().to_path_buf(),
            gen_cache_dir,
            explicit_genhost.as_deref(),
            DEFAULT_IDLE_TIMEOUT,
            Some(state.docs.clone()),
            move || {
                let _ = compile_tx.send(CompileCommand::FilesChanged {
                    rescan: true,
                    hint_path: None,
                });
            },
        )
    });

    // Kick off Lane 2 startup sequence (warm snapshot -> reindex -> compile)
    // and background generator stamp verification.
    let _ = compile_tx.send(CompileCommand::Startup);
    if let Some(ref gh) = genhost {
        gh.startup_check();
    }

    loop {
        // Compute optional timeout for push-diagnostics debounce.
        let tick = next_push_at.map(|deadline| {
            let now = Instant::now();
            let wait = deadline.saturating_duration_since(now);
            crossbeam_channel::after(wait)
        });

        enum Event {
            Client(Option<Message>),
            Out(Option<Outbound>),
            PushDiagTick,
        }

        let event = if let Some(ref tick_rx) = tick {
            select! {
                recv(connection.receiver) -> msg => Event::Client(msg.ok()),
                recv(outbox_rx) -> out => Event::Out(out.ok()),
                recv(tick_rx) -> _ => Event::PushDiagTick,
            }
        } else {
            select! {
                recv(connection.receiver) -> msg => Event::Client(msg.ok()),
                recv(outbox_rx) -> out => Event::Out(out.ok()),
            }
        };

        match event {
            Event::Client(None) => {
                log_info!("client disconnected; shutting down");
                break;
            }
            Event::Out(None) => break,
            Event::PushDiagTick => {
                next_push_at = None;
                if !state.client_caps.pull_diagnostics && !pending_push_diags.is_empty() {
                    let uris: Vec<String> = pending_push_diags.drain().collect();
                    let _ = heavy_low_tx.send(HeavyJob::PushDiagnostics(uris));
                }
            }
            Event::Out(Some(outbound)) => match outbound {
                Outbound::Response(resp) => {
                    in_flight.remove(&resp.id);
                    if connection.sender.send(Message::Response(resp)).is_err() {
                        break;
                    }
                }
                Outbound::Notification(notif) => {
                    if connection
                        .sender
                        .send(Message::Notification(notif))
                        .is_err()
                    {
                        break;
                    }
                }
                Outbound::ServerRequest { method, params } => {
                    let id = RequestId::from(next_server_req_id.fetch_add(1, Ordering::Relaxed));
                    let req = Request { id, method, params };
                    if connection.sender.send(Message::Request(req)).is_err() {
                        break;
                    }
                }
                Outbound::CompileUpdated { compile_gen } => {
                    log_debug!("compile_gen updated to {compile_gen}");
                    send_workspace_refreshes(&state, &connection, &next_server_req_id);
                    if !state.client_caps.pull_diagnostics {
                        let open_uris: Vec<String> = state
                            .docs
                            .all()
                            .into_iter()
                            .map(|d| d.uri)
                            .filter(|u| !is_virtual_uri(u))
                            .collect();
                        if !open_uris.is_empty() {
                            let _ = heavy_low_tx.send(HeavyJob::PushDiagnostics(open_uris));
                        }
                    }
                }
            },
            Event::Client(Some(message)) => match message {
                Message::Response(_resp) => {
                    // Responses to our server->client requests (progress/create, refresh, registerCapability).
                }
                Message::Notification(notif) => {
                    if notif.method == "exit" {
                        log_info!("received exit notification");
                        break;
                    }
                    handle_notification(
                        &state,
                        notif,
                        &mut in_flight,
                        &compile_tx,
                        genhost.as_ref(),
                        &mut pending_push_diags,
                        &mut next_push_at,
                        &connection,
                    );
                }
                Message::Request(req) => {
                    if req.method == "shutdown" {
                        log_info!("received shutdown request");
                        shutdown_requested = true;
                        let _ = compile_tx.send(CompileCommand::Shutdown);
                        if let Some(ref gh) = genhost {
                            gh.signal_shutdown();
                        }
                        let resp = Response::new_ok(req.id, Value::Null);
                        let _ = connection.sender.send(Message::Response(resp));
                        continue;
                    }
                    if shutdown_requested {
                        let resp = Response::new_err(
                            req.id,
                            lsp_server::ErrorCode::InvalidRequest as i32,
                            "server is shutting down".to_owned(),
                        );
                        let _ = connection.sender.send(Message::Response(resp));
                        continue;
                    }

                    let cancel = Arc::new(AtomicBool::new(false));
                    in_flight.insert(req.id.clone(), cancel.clone());
                    let lane = classify_lane(&req.method, &req.params);
                    let job = WorkerJob {
                        request: req,
                        cancel,
                    };
                    match lane {
                        Lane::Interactive => {
                            let _ = interactive_tx.send(job);
                        }
                        Lane::HeavyHigh => {
                            let _ = heavy_high_tx.send(HeavyJob::Request(job));
                        }
                        Lane::HeavyLow => {
                            let _ = heavy_low_tx.send(HeavyJob::Request(job));
                        }
                    }
                }
            },
        }
    }

    // Cancel all in-flight jobs and join background threads cleanly.
    for token in in_flight.values() {
        token.store(true, Ordering::Release);
    }
    let deadline = Instant::now() + EXIT_GRACE;
    if let Some(ref mut gh) = genhost {
        gh.shutdown_by(deadline);
    }
    let _ = compile_tx.send(CompileCommand::Shutdown);
    drop(interactive_tx);
    drop(heavy_high_tx);
    drop(heavy_low_tx);
    drop(compile_tx);
    drop(outbox_tx);
    drop(outbox_rx);

    for handle in worker_handles.into_iter().chain([compiler_handle]) {
        join_by(handle, deadline);
    }
}

/// Joins `thread` if it ends by `deadline`, and leaves it running otherwise.
pub(crate) fn join_by(thread: std::thread::JoinHandle<()>, deadline: Instant) {
    while !thread.is_finished() {
        if Instant::now() >= deadline {
            return;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let _ = thread.join();
}

/// Lane 1a worker loop: dedicated exclusively to interactive user-facing requests.
fn interactive_worker_loop(
    state: &Arc<ServerState>,
    interactive_rx: &Receiver<WorkerJob>,
    outbox: &Sender<Outbound>,
) {
    while let Ok(job) = interactive_rx.recv() {
        if !execute_worker_job(state, job, outbox) {
            break;
        }
    }
}

/// Lane 1b worker loop: dedicated to heavy/background work with strict priority
/// for explicit user requests (`heavy_high_rx`) over background Code Vision /
/// diagnostics (`heavy_low_rx`).
fn heavy_worker_loop(
    state: &Arc<ServerState>,
    heavy_high_rx: &Receiver<HeavyJob>,
    heavy_low_rx: &Receiver<HeavyJob>,
    outbox: &Sender<Outbound>,
) {
    loop {
        let job = select_biased! {
            recv(heavy_high_rx) -> msg => match msg {
                Ok(job) => job,
                Err(_) => break,
            },
            recv(heavy_low_rx) -> msg => match msg {
                Ok(job) => job,
                Err(_) => break,
            },
        };

        match job {
            HeavyJob::Request(worker_job) => {
                if !execute_worker_job(state, worker_job, outbox) {
                    break;
                }
            }
            HeavyJob::PushDiagnostics(uris) => {
                for uri in uris {
                    if is_virtual_uri(&uri) {
                        continue;
                    }
                    if let Some(params) =
                        handlers::diagnostics::compute_push_diagnostics(state, &uri)
                    {
                        let notif =
                            Notification::new("textDocument/publishDiagnostics".to_owned(), params);
                        if outbox.send(Outbound::Notification(notif)).is_err() {
                            return;
                        }
                    }
                }
            }
        }
    }
}

fn execute_worker_job(state: &Arc<ServerState>, job: WorkerJob, outbox: &Sender<Outbound>) -> bool {
    let id = job.request.id.clone();
    if job.cancel.load(Ordering::Acquire) {
        return outbox
            .send(Outbound::Response(Response {
                id,
                result: None,
                error: Some(RpcFailure::RequestCancelled.into_response_error()),
            }))
            .is_ok();
    }

    let response = match handlers::dispatch(state, &job.request, &job.cancel, outbox) {
        Ok(value) => Response::new_ok(id, value),
        Err(failure) => Response {
            id,
            result: None,
            error: Some(failure.into_response_error()),
        },
    };
    outbox.send(Outbound::Response(response)).is_ok()
}

/// Lane 0 immediate notification handler (<1 ms, never blocks).
#[allow(clippy::too_many_arguments)]
fn handle_notification(
    state: &ServerState,
    notif: Notification,
    in_flight: &mut HashMap<RequestId, CancelToken>,
    compile_tx: &Sender<CompileCommand>,
    genhost: Option<&GenHostHandle>,
    pending_push_diags: &mut HashSet<String>,
    next_push_at: &mut Option<Instant>,
    connection: &Connection,
) {
    match notif.method.as_str() {
        "$/cancelRequest" => {
            if let Some(id_val) = notif.params.get("id")
                && let Ok(id) = serde_json::from_value::<RequestId>(id_val.clone())
                && let Some(token) = in_flight.get(&id)
            {
                token.store(true, Ordering::Release);
            }
        }
        "textDocument/didOpen" => {
            let Ok(params) = serde_json::from_value::<DidOpenTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri.to_string();
            if is_virtual_uri(&uri) {
                return;
            }
            let Some(path) = state.paths.uri_to_session_path(&uri) else {
                return;
            };
            let version = params.text_document.version;
            let text = params.text_document.text;
            let session_text = state.session_text_for(&path, &text);
            let _ = state
                .session
                .open_text(&path, session_text.as_deref().unwrap_or(&text));
            if let Some(gh) = genhost
                && !state.is_in_generated_place(&path)
            {
                gh.notify_file_opened(path.clone());
            }
            state.docs.open(uri.clone(), path, version, text);
            if !state.client_caps.pull_diagnostics {
                pending_push_diags.insert(uri);
                *next_push_at = Some(Instant::now() + Duration::from_millis(50));
            }
        }
        "textDocument/didChange" => {
            let Ok(params) = serde_json::from_value::<DidChangeTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri.to_string();
            if is_virtual_uri(&uri) {
                return;
            }
            let version = params.text_document.version;
            if let Some(updated) = state
                .docs
                .apply_changes(&uri, version, params.content_changes)
            {
                // Never recompile on typing: `Session::set_text` + `Speculation` answer live.
                let session_text = state.session_text_for(&updated.path, &updated.text);
                let _ = state.session.set_text(
                    &updated.path,
                    session_text.as_deref().unwrap_or(&updated.text),
                );
                if !state.client_caps.pull_diagnostics {
                    pending_push_diags.insert(uri);
                    *next_push_at = Some(Instant::now() + PUSH_DIAG_DEBOUNCE);
                }
            }
        }
        "textDocument/didSave" => {
            let Ok(params) = serde_json::from_value::<DidSaveTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri.to_string();
            if is_virtual_uri(&uri) {
                return;
            }
            if let Some(text) = params.text
                && let Some(open) = state.docs.get(&uri)
            {
                let session_text = state.session_text_for(&open.path, &text);
                let _ = state
                    .session
                    .set_text(&open.path, session_text.as_deref().unwrap_or(&text));
                state.docs.open(uri.clone(), open.path, open.version, text);
            }
            let saved_path = state.paths.uri_to_session_path(&uri);
            if let Some(gh) = genhost
                && let Some(ref path) = saved_path
                && !state.is_in_generated_place(path)
            {
                gh.notify_files_changed(vec![path.clone()], is_genhost_config_path(&uri));
            }
            let _ = compile_tx.send(CompileCommand::FilesChanged {
                rescan: false,
                hint_path: saved_path,
            });
        }
        "textDocument/didClose" => {
            let Ok(params) = serde_json::from_value::<DidCloseTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri.to_string();
            if is_virtual_uri(&uri) {
                return;
            }
            if let Some(closed) = state.docs.close(&uri) {
                state.session.close(&closed.path);
                if !state.client_caps.pull_diagnostics {
                    let clear = PublishDiagnosticsParams {
                        uri: params.text_document.uri,
                        diagnostics: Vec::new(),
                        version: None,
                    };
                    let notif =
                        Notification::new("textDocument/publishDiagnostics".to_owned(), clear);
                    let _ = connection.sender.send(Message::Notification(notif));
                }
            }
        }
        "workspace/didChangeWatchedFiles" => {
            let Ok(params) = serde_json::from_value::<DidChangeWatchedFilesParams>(notif.params)
            else {
                return;
            };
            let mut relevant = false;
            let mut gh_paths = Vec::new();
            let mut gh_config_changed = false;
            let mut generated_wiped = false;
            let generated = &state.generated_places[0];

            for ev in &params.changes {
                let uri = ev.uri.as_str();
                if is_virtual_uri(uri) {
                    continue;
                }
                let path_opt = state.paths.uri_to_session_path(uri);
                // What `rustlyn-genhost` writes says so itself: an event for it
                // would start it again. If its folder is deleted altogether —
                // Unity's `Library` with it — the stamp check runs once more.
                if let Some(ref p) = path_opt
                    && state.is_in_generated_place(p)
                {
                    if ev.typ == lsp_types::FileChangeType::DELETED && !generated.exists() {
                        generated_wiped = true;
                    }
                    continue;
                }

                if is_watched_path(uri) {
                    relevant = true;
                }
                if is_genhost_config_path(uri) {
                    gh_config_changed = true;
                    if let Some(path) = path_opt {
                        gh_paths.push(path);
                    }
                } else if uri.to_ascii_lowercase().ends_with(".cs")
                    && let Some(path) = path_opt
                {
                    gh_paths.push(path);
                }
            }
            if let Some(gh) = genhost {
                if generated_wiped {
                    gh.startup_check();
                } else if !gh_paths.is_empty() || gh_config_changed {
                    gh.notify_files_changed(gh_paths, gh_config_changed);
                }
            }
            if relevant {
                let _ = compile_tx.send(CompileCommand::FilesChanged {
                    rescan: true,
                    hint_path: None,
                });
            }
        }
        _ => {}
    }
}

fn is_watched_path(uri: &str) -> bool {
    let lower = uri.to_ascii_lowercase();
    lower.ends_with(".cs")
        || lower.ends_with(".csproj")
        || lower.ends_with(".sln")
        || lower.ends_with(".slnx")
        || lower.ends_with(".asmdef")
        || lower.ends_with(".asmref")
        || lower.ends_with(".editorconfig")
        || lower.ends_with(".rsp")
}

fn is_genhost_config_path(uri: &str) -> bool {
    let lower = uri.to_ascii_lowercase();
    lower.ends_with(".rsp")
        || lower.ends_with(".csproj")
        || lower.ends_with(".dll")
        || lower.ends_with(".editorconfig")
        || lower.ends_with(".globalconfig")
}

/// Outcome of `run_startup_compile` used by `compiler_loop` to schedule
/// deferred warm verification / reindexing or snapshot persistence.
enum StartupOutcome {
    WarmLoaded,
    ColdCompiled { changed: bool },
}

/// Lane 2 serialized background compiler/indexer loop.
fn compiler_loop(
    state: &Arc<ServerState>,
    rx: &Receiver<CompileCommand>,
    outbox: &Sender<Outbound>,
) {
    let mut cached_files: Option<Vec<PathBuf>> = None;
    let mut dirty_snapshot = false;
    let mut save_deadline: Option<Instant> = None;
    let mut verify_deadline: Option<Instant> = None;
    let mut reindex_deadline: Option<Instant> = None;

    loop {
        let next_deadline = [save_deadline, verify_deadline, reindex_deadline]
            .into_iter()
            .flatten()
            .min();

        let cmd = if let Some(deadline) = next_deadline {
            let wait = deadline.saturating_duration_since(Instant::now());
            match rx.recv_timeout(wait) {
                Ok(cmd) => Some(cmd),
                Err(crossbeam_channel::RecvTimeoutError::Timeout) => {
                    let now = Instant::now();
                    if save_deadline.is_some_and(|d| d <= now) {
                        save_deadline = None;
                        if dirty_snapshot {
                            persist_snapshot(state);
                            dirty_snapshot = false;
                        }
                    } else if verify_deadline.is_some_and(|d| d <= now) {
                        verify_deadline = None;
                        let changed = run_warm_verify_compile(state, outbox, &mut cached_files);
                        if changed {
                            dirty_snapshot = true;
                            save_deadline = Some(Instant::now() + SNAPSHOT_SAVE_DEBOUNCE);
                        }
                    } else if reindex_deadline.is_some_and(|d| d <= now) {
                        reindex_deadline = None;
                        run_deferred_reindex(state, &mut cached_files);
                    }
                    continue;
                }
                Err(crossbeam_channel::RecvTimeoutError::Disconnected) => None,
            }
        } else {
            rx.recv().ok()
        };

        let Some(cmd) = cmd else {
            if dirty_snapshot {
                persist_snapshot(state);
            }
            break;
        };

        match cmd {
            CompileCommand::Shutdown => {
                if dirty_snapshot {
                    persist_snapshot(state);
                }
                break;
            }
            CompileCommand::Startup => {
                match run_startup_compile(state, outbox, &mut cached_files) {
                    StartupOutcome::WarmLoaded => {
                        let now = Instant::now();
                        verify_deadline = Some(now + WARM_VERIFY_DELAY);
                        reindex_deadline = Some(now + DEFERRED_REINDEX_DELAY);
                    }
                    StartupOutcome::ColdCompiled { changed } => {
                        if changed {
                            dirty_snapshot = true;
                            save_deadline = Some(Instant::now() + SNAPSHOT_SAVE_DEBOUNCE);
                        }
                    }
                }
            }
            CompileCommand::FilesChanged {
                mut rescan,
                hint_path,
            } => {
                let mut hints: Vec<PathBuf> = hint_path.into_iter().collect();
                // Coalesce bursty save / file-watcher notifications.
                let mut shutting_down = false;
                loop {
                    match rx.recv_timeout(RECOMPILE_DEBOUNCE) {
                        Ok(CompileCommand::FilesChanged {
                            rescan: more_rescan,
                            hint_path: more_hint,
                        }) => {
                            rescan |= more_rescan;
                            if let Some(p) = more_hint {
                                hints.push(p);
                            }
                        }
                        Ok(CompileCommand::Startup) => {}
                        Ok(CompileCommand::Shutdown) => {
                            shutting_down = true;
                            break;
                        }
                        Err(crossbeam_channel::RecvTimeoutError::Timeout) => break,
                        Err(crossbeam_channel::RecvTimeoutError::Disconnected) => {
                            shutting_down = true;
                            break;
                        }
                    }
                }
                if shutting_down {
                    if dirty_snapshot {
                        persist_snapshot(state);
                    }
                    break;
                }
                // An explicit file change supersedes any pending startup freshness check.
                verify_deadline = None;
                if !rescan
                    && let Some(ref known) = cached_files
                    && hints.iter().any(|p| known.binary_search(p).is_err())
                {
                    rescan = true;
                }
                let changed = run_incremental_compile(state, outbox, &mut cached_files, rescan);
                if changed {
                    dirty_snapshot = true;
                    save_deadline = Some(Instant::now() + SNAPSHOT_SAVE_DEBOUNCE);
                }
                // Defer ProjectIndex refresh until saves settle so `Ctrl+S` never
                // pays full-workspace reindex overhead.
                reindex_deadline = Some(Instant::now() + DEFERRED_REINDEX_DELAY);
            }
        }
    }
}

fn run_startup_compile(
    state: &Arc<ServerState>,
    outbox: &Sender<Outbound>,
    cached_files: &mut Option<Vec<PathBuf>>,
) -> StartupOutcome {
    let started = Instant::now();
    emit_server_status(state, outbox, false);
    emit_progress_begin(
        state,
        outbox,
        "Loading C# workspace",
        Some("Checking snapshot"),
    );

    // Step 1: Try warm snapshot first (~0.8–4s on large Unity solutions).
    match state.run_deep(|| state.session.load_compilation()) {
        Ok(Some(compiled)) => {
            log_info!(
                "loaded warm compilation snapshot ({} files, {} refs) in {} ms",
                compiled.files,
                compiled.references,
                compiled.milliseconds
            );
            state.refresh_known_paths();
            let compile_gen = state.bump_compile_gen();
            let _ = outbox.send(Outbound::CompileUpdated { compile_gen });
            // Mark the server ready immediately and yield CPU so active tabs
            // receive initial semantic tokens & diagnostics without contending
            // against background reindexing or workspace verification.
            emit_progress_end(state, outbox, "Ready");
            emit_server_status(state, outbox, true);
            return StartupOutcome::WarmLoaded;
        }
        Ok(None) => {}
        Err(err) => {
            log_warn!("failed to load compilation snapshot: {err:?}");
        }
    }

    // Step 2 (cold start): discover workspace `.cs` files, reindex, and compile.
    emit_progress_report(state, outbox, "Indexing C# files");
    let files: Vec<PathBuf> = discover_cs_files(state.paths.root());
    if let Ok(report) = state.run_deep(|| state.session.reindex(&files)) {
        log_info!(
            "indexed {} files ({} reused, {} parsed) in {} ms",
            report.files,
            report.reused,
            report.parsed,
            started.elapsed().as_millis()
        );
    }
    state.refresh_known_paths();

    emit_progress_report(state, outbox, "Compiling C# workspace");
    let changed = match state.run_deep(|| state.session.compile(&files)) {
        Ok(compiled) => {
            log_info!(
                "compiled {:?} workspace ({} projects, {} files, {} refs, unchanged={}) in {} ms (total {} ms)",
                compiled.kind,
                compiled.projects,
                compiled.files,
                compiled.references,
                compiled.unchanged,
                compiled.milliseconds,
                started.elapsed().as_millis()
            );
            state.refresh_known_paths();
            let compile_gen = state.bump_compile_gen();
            let _ = outbox.send(Outbound::CompileUpdated { compile_gen });
            !compiled.unchanged
        }
        Err(err) => {
            log_error!("workspace compilation failed: {err:?}");
            false
        }
    };
    *cached_files = Some(files);

    emit_progress_end(state, outbox, "Ready");
    emit_server_status(state, outbox, true);
    StartupOutcome::ColdCompiled { changed }
}

/// Verifies a warm-loaded snapshot against current disk files without running
/// the heavyweight `ProjectIndex` rebuild up front.
fn run_warm_verify_compile(
    state: &Arc<ServerState>,
    outbox: &Sender<Outbound>,
    cached_files: &mut Option<Vec<PathBuf>>,
) -> bool {
    let scan_started = Instant::now();
    let files = discover_cs_files(state.paths.root());
    let scan_ms = scan_started.elapsed().as_millis();

    let changed = match state.run_deep(|| state.session.compile(&files)) {
        Ok(compiled) => {
            log_info!(
                "verified {:?} workspace ({} projects, {} files, {} refs, unchanged={}, scan={} ms) in {} ms",
                compiled.kind,
                compiled.projects,
                compiled.files,
                compiled.references,
                compiled.unchanged,
                scan_ms,
                compiled.milliseconds
            );
            if !compiled.unchanged {
                state.refresh_known_paths();
                let compile_gen = state.bump_compile_gen();
                let _ = outbox.send(Outbound::CompileUpdated { compile_gen });
            }
            !compiled.unchanged
        }
        Err(err) => {
            log_error!("warm workspace verification failed: {err:?}");
            false
        }
    };
    *cached_files = Some(files);
    changed
}

/// Low-urgency background `ProjectIndex` refresh for `workspace/symbol`.
fn run_deferred_reindex(state: &Arc<ServerState>, cached_files: &mut Option<Vec<PathBuf>>) {
    let started = Instant::now();
    let files = cached_files.get_or_insert_with(|| discover_cs_files(state.paths.root()));
    if let Ok(report) = state.run_deep(|| state.session.reindex(files)) {
        log_info!(
            "deferred reindex: {} files ({} reused, {} parsed) in {} ms",
            report.files,
            report.reused,
            report.parsed,
            started.elapsed().as_millis()
        );
        state.refresh_known_paths();
    }
}

fn run_incremental_compile(
    state: &Arc<ServerState>,
    outbox: &Sender<Outbound>,
    cached_files: &mut Option<Vec<PathBuf>>,
    rescan: bool,
) -> bool {
    let started = Instant::now();
    let had_semantic = state.session.semantic().is_some();
    if !had_semantic {
        emit_server_status(state, outbox, false);
    }

    let scan_ms = if rescan || cached_files.is_none() {
        let scan_started = Instant::now();
        *cached_files = Some(discover_cs_files(state.paths.root()));
        scan_started.elapsed().as_millis()
    } else {
        0
    };
    let files = cached_files.as_deref().unwrap_or(&[]);

    let changed = match state.run_deep(|| state.session.compile(files)) {
        Ok(compiled) => {
            log_info!(
                "incremental compile ({} files, unchanged={}, scan={} ms) in {} ms",
                compiled.files,
                compiled.unchanged,
                scan_ms,
                started.elapsed().as_millis()
            );
            if !compiled.unchanged {
                state.refresh_known_paths();
                let compile_gen = state.bump_compile_gen();
                let _ = outbox.send(Outbound::CompileUpdated { compile_gen });
            }
            !compiled.unchanged
        }
        Err(err) => {
            log_error!("incremental compile failed: {err:?}");
            false
        }
    };

    if !had_semantic {
        emit_server_status(state, outbox, true);
    }
    changed
}

fn persist_snapshot(state: &ServerState) {
    let started = Instant::now();
    match state.run_deep(|| state.session.save_compilation()) {
        Ok(Ok(true)) => {
            log_info!(
                "saved compilation snapshot in {} ms",
                started.elapsed().as_millis()
            );
        }
        Ok(Ok(false)) => {}
        Ok(Err(io_err)) => {
            log_warn!("failed to save compilation snapshot: {io_err}");
        }
        Err(rpc_err) => {
            log_warn!("panic while saving compilation snapshot: {rpc_err:?}");
        }
    }
}

fn emit_server_status(state: &ServerState, outbox: &Sender<Outbound>, quiescent: bool) {
    if !state.client_caps.server_status_notification {
        return;
    }
    let notif = Notification::new(
        "experimental/serverStatus".to_owned(),
        json!({
            "health": "ok",
            "quiescent": quiescent,
        }),
    );
    let _ = outbox.send(Outbound::Notification(notif));
}

fn emit_progress_begin(
    state: &ServerState,
    outbox: &Sender<Outbound>,
    title: &str,
    message: Option<&str>,
) {
    if !state.client_caps.work_done_progress {
        return;
    }
    let _ = outbox.send(Outbound::ServerRequest {
        method: "window/workDoneProgress/create".to_owned(),
        params: json!({ "token": PROGRESS_TOKEN }),
    });
    let mut value = json!({
        "kind": "begin",
        "title": title,
    });
    if let Some(msg) = message {
        value["message"] = json!(msg);
    }
    let _ = outbox.send(Outbound::Notification(Notification::new(
        "$/progress".to_owned(),
        json!({
            "token": PROGRESS_TOKEN,
            "value": value,
        }),
    )));
}

fn emit_progress_report(state: &ServerState, outbox: &Sender<Outbound>, message: &str) {
    if !state.client_caps.work_done_progress {
        return;
    }
    let _ = outbox.send(Outbound::Notification(Notification::new(
        "$/progress".to_owned(),
        json!({
            "token": PROGRESS_TOKEN,
            "value": {
                "kind": "report",
                "message": message,
            }
        }),
    )));
}

fn emit_progress_end(state: &ServerState, outbox: &Sender<Outbound>, message: &str) {
    if !state.client_caps.work_done_progress {
        return;
    }
    let _ = outbox.send(Outbound::Notification(Notification::new(
        "$/progress".to_owned(),
        json!({
            "token": PROGRESS_TOKEN,
            "value": {
                "kind": "end",
                "message": message,
            }
        }),
    )));
}

fn send_watch_registration(connection: &Connection, next_id: &AtomicI32) {
    let watchers: Vec<Value> = WATCH_PATTERNS
        .iter()
        .map(|glob| json!({ "globPattern": glob }))
        .collect();
    let req = Request {
        id: RequestId::from(next_id.fetch_add(1, Ordering::Relaxed)),
        method: "client/registerCapability".to_owned(),
        params: json!({
            "registrations": [{
                "id": "rustlyn-watched-files",
                "method": "workspace/didChangeWatchedFiles",
                "registerOptions": {
                    "watchers": watchers,
                }
            }]
        }),
    };
    let _ = connection.sender.send(Message::Request(req));
}

fn send_workspace_refreshes(state: &ServerState, connection: &Connection, next_id: &AtomicI32) {
    let send = |method: &str| {
        let req = Request {
            id: RequestId::from(next_id.fetch_add(1, Ordering::Relaxed)),
            method: method.to_owned(),
            params: Value::Null,
        };
        let _ = connection.sender.send(Message::Request(req));
    };

    if state.client_caps.diagnostic_refresh {
        send("workspace/diagnostic/refresh");
    }
    if state.client_caps.semantic_tokens_refresh {
        send("workspace/semanticTokens/refresh");
    }
    if state.client_caps.inlay_hint_refresh {
        send("workspace/inlayHint/refresh");
    }
    if state.client_caps.code_lens_refresh {
        send("workspace/codeLens/refresh");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_lane_separates_interactive_heavy_high_and_heavy_low() {
        let empty = json!({});

        // Interactive requests always run on the dedicated interactive pool.
        for method in [
            "textDocument/definition",
            "textDocument/typeDefinition",
            "textDocument/hover",
            "textDocument/completion",
            "completionItem/resolve",
            "textDocument/signatureHelp",
            "textDocument/semanticTokens/full",
            "textDocument/semanticTokens/range",
            "textDocument/documentHighlight",
            "textDocument/documentSymbol",
            "textDocument/inlayHint",
            "textDocument/prepareRename",
            "textDocument/rename",
            "textDocument/codeAction",
            "codeAction/resolve",
            "textDocument/formatting",
            "textDocument/rangeFormatting",
            "textDocument/onTypeFormatting",
            "textDocument/selectionRange",
            "workspace/textDocumentContent",
            "workspace/executeCommand",
        ] {
            assert_eq!(
                classify_lane(method, &empty),
                Lane::Interactive,
                "expected Interactive lane for {method}"
            );
        }

        // User-initiated Find Usages carries `partialResultToken` -> HeavyHigh.
        assert_eq!(
            classify_lane(
                "textDocument/references",
                &json!({ "partialResultToken": "refs-1" })
            ),
            Lane::HeavyHigh
        );
        assert_eq!(
            classify_lane(
                "textDocument/references",
                &json!({ "partialResultToken": 7 })
            ),
            Lane::HeavyHigh
        );

        // Background Code Vision references (no token or null token) -> HeavyLow.
        assert_eq!(
            classify_lane("textDocument/references", &empty),
            Lane::HeavyLow
        );
        assert_eq!(
            classify_lane(
                "textDocument/references",
                &json!({ "partialResultToken": null })
            ),
            Lane::HeavyLow
        );

        // Background diagnostics and Code Vision implementations -> HeavyLow.
        assert_eq!(
            classify_lane("textDocument/diagnostic", &empty),
            Lane::HeavyLow
        );
        assert_eq!(
            classify_lane("textDocument/implementation", &empty),
            Lane::HeavyLow
        );

        // Explicit hierarchies and workspace symbol search -> HeavyHigh.
        for method in [
            "textDocument/prepareCallHierarchy",
            "callHierarchy/incomingCalls",
            "callHierarchy/outgoingCalls",
            "textDocument/prepareTypeHierarchy",
            "typeHierarchy/supertypes",
            "typeHierarchy/subtypes",
            "workspace/symbol",
        ] {
            assert_eq!(
                classify_lane(method, &empty),
                Lane::HeavyHigh,
                "expected HeavyHigh lane for {method}"
            );
        }
    }

    #[test]
    fn a_thread_that_does_not_end_is_left() {
        let (tx, rx) = crossbeam_channel::unbounded::<()>();
        let busy = std::thread::spawn(move || {
            let _ = rx.recv();
        });
        let started = Instant::now();
        join_by(busy, started + Duration::from_millis(30));
        assert!(started.elapsed() < Duration::from_secs(5));
        drop(tx);
        join_by(std::thread::spawn(|| {}), Instant::now() + EXIT_GRACE);
    }

    #[test]
    fn heavy_high_preempts_queued_heavy_low_in_biased_select() {
        let (high_tx, high_rx) = crossbeam_channel::unbounded::<&'static str>();
        let (low_tx, low_rx) = crossbeam_channel::unbounded::<&'static str>();

        low_tx.send("code-vision-1").unwrap();
        low_tx.send("code-vision-2").unwrap();
        high_tx.send("user-find-usages").unwrap();

        let mut order = Vec::new();
        for _ in 0..3 {
            let next = select_biased! {
                recv(high_rx) -> msg => msg.unwrap(),
                recv(low_rx) -> msg => msg.unwrap(),
            };
            order.push(next);
        }
        assert_eq!(
            order,
            vec!["user-find-usages", "code-vision-1", "code-vision-2"]
        );
    }
}
