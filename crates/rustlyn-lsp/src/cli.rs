//! Command-line interface parsing and OS cache directory resolution.

use std::path::{Path, PathBuf};

use rustlyn_ide::generated_code;

use crate::log::LogLevel;
use crate::log_warn;

/// Parsed CLI configuration for `rustlyn-lsp`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CliArgs {
    /// Transport over stdin/stdout (`--stdio`).
    pub stdio: bool,
    /// Optional explicit cache directory override (`--cache-dir <path>`).
    pub cache_dir: Option<PathBuf>,
    /// Optional external generated-code folder (`--generated-dir <path>`).
    pub generated_dir: Option<PathBuf>,
    /// Optional explicit path to `rustlyn-genhost` executable or DLL (`--genhost <path>`).
    pub genhost: Option<PathBuf>,
    /// Stderr logging verbosity (`--log-level <error|warn|info|debug>`).
    pub log_level: LogLevel,
}

/// Action requested by CLI flags that exit before starting the server.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CliAction {
    Run(CliArgs),
    Help,
    Version,
}

impl CliArgs {
    /// Parses CLI arguments (excluding argv[0]).
    pub fn parse<I, S>(iter: I) -> Result<CliAction, String>
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let mut stdio = false;
        let mut cache_dir = None;
        let mut generated_dir = None;
        let mut genhost = None;
        let mut log_level = LogLevel::Info;

        let mut args = iter.into_iter();
        while let Some(raw) = args.next() {
            let arg = raw.as_ref();
            match arg {
                "-h" | "--help" => return Ok(CliAction::Help),
                "-V" | "--version" => return Ok(CliAction::Version),
                "--stdio" => stdio = true,
                "--cache-dir" => {
                    let value = args
                        .next()
                        .ok_or_else(|| "--cache-dir requires a path argument".to_owned())?;
                    cache_dir = Some(PathBuf::from(value.as_ref()));
                }
                "--generated-dir" => {
                    let value = args
                        .next()
                        .ok_or_else(|| "--generated-dir requires a path argument".to_owned())?;
                    generated_dir = Some(PathBuf::from(value.as_ref()));
                }
                "--genhost" => {
                    let value = args
                        .next()
                        .ok_or_else(|| "--genhost requires a path argument".to_owned())?;
                    genhost = Some(PathBuf::from(value.as_ref()));
                }
                "--log-level" => {
                    let value = args
                        .next()
                        .ok_or_else(|| "--log-level requires error|warn|info|debug".to_owned())?;
                    log_level = LogLevel::parse(value.as_ref())?;
                }
                other if other.starts_with("--cache-dir=") => {
                    cache_dir = Some(PathBuf::from(&other["--cache-dir=".len()..]));
                }
                other if other.starts_with("--generated-dir=") => {
                    generated_dir = Some(PathBuf::from(&other["--generated-dir=".len()..]));
                }
                other if other.starts_with("--genhost=") => {
                    genhost = Some(PathBuf::from(&other["--genhost=".len()..]));
                }
                other if other.starts_with("--log-level=") => {
                    log_level = LogLevel::parse(&other["--log-level=".len()..])?;
                }
                other => return Err(format!("unknown argument: {other}")),
            }
        }

        // Default to stdio when invoked with no transport flag (matches common LSP conventions).
        if !stdio {
            stdio = true;
        }

        Ok(CliAction::Run(Self {
            stdio,
            cache_dir,
            generated_dir,
            genhost,
            log_level,
        }))
    }
}

/// Help message printed on `--help`.
pub const USAGE: &str = "\
Usage: rustlyn-lsp --stdio [OPTIONS]

Options:
  --stdio                        Communicate over stdin/stdout (default)
  --cache-dir <path>             Keep the compilation and the index here, not in the project
  --generated-dir <path>         Directory containing pre-generated C# source (<assembly>/**/*.cs)
  --genhost <path>               Path to rustlyn-genhost executable or DLL
  --log-level <level>            Log level: error | warn | info | debug (default: info)
  -h, --help                     Print help
  -V, --version                  Print version
";

/// Returns the OS-appropriate base cache directory outside any workspace: for
/// what projects share, and for a project that cannot be written to.
#[must_use]
pub fn default_cache_base() -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(local) = std::env::var_os("LOCALAPPDATA").filter(|v| !v.is_empty()) {
            return PathBuf::from(local).join("rustlyn").join("cache");
        }
        if let Some(profile) = std::env::var_os("USERPROFILE").filter(|v| !v.is_empty()) {
            return PathBuf::from(profile)
                .join("AppData")
                .join("Local")
                .join("rustlyn")
                .join("cache");
        }
    }
    #[cfg(not(windows))]
    {
        if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
            return PathBuf::from(xdg).join("rustlyn");
        }
        if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
            return PathBuf::from(home).join(".cache").join("rustlyn");
        }
    }
    std::env::temp_dir().join("rustlyn-cache")
}

/// Resolves `(workspace_cache_dir, shared_assembly_cache_dir)` for `canonical_root`.
///
/// The workspace's is in the workspace itself ([`generated_code::home`]), so
/// that it goes when the project does, or outside where the project cannot be
/// written to. Decompiled assemblies are the same for every project and are
/// shared by all, outside.
#[must_use]
pub fn resolve_cache_dirs(explicit: Option<&Path>, canonical_root: &Path) -> (PathBuf, PathBuf) {
    if let Some(dir) = explicit {
        return (dir.to_path_buf(), dir.join("assemblies"));
    }
    let base = default_cache_base();
    let outside = base.join(hash_root(canonical_root));
    let workspace = match generated_code::make_home(canonical_root) {
        Ok(home) => {
            // Where earlier versions kept it, hundreds of megabytes nobody
            // would find again.
            if outside.is_dir() {
                std::thread::spawn(move || std::fs::remove_dir_all(outside));
            }
            home
        }
        Err(error) => {
            log_warn!(
                "cannot write to '{}' ({error}): keeping the cache in '{}'",
                generated_code::home(canonical_root).display(),
                outside.display()
            );
            outside
        }
    };
    (workspace, base.join("assemblies"))
}

/// Stable 64-bit FNV-1a hash of the canonical root path (case-insensitive on Windows).
#[must_use]
pub fn hash_root(canonical_root: &Path) -> String {
    let raw = canonical_root.to_string_lossy();
    let normalized: String = if cfg!(windows) {
        raw.replace('/', "\\").to_ascii_lowercase()
    } else {
        raw.into_owned()
    };
    format!("{:016x}", fnv1a64(normalized.as_bytes()))
}

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

pub(crate) fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut hash = FNV_OFFSET_BASIS;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_cli_flags() {
        let action = CliArgs::parse([
            "--stdio",
            "--cache-dir",
            "/tmp/cache",
            "--generated-dir=/tmp/gen",
            "--log-level",
            "debug",
        ])
        .expect("valid args");
        assert_eq!(
            action,
            CliAction::Run(CliArgs {
                stdio: true,
                cache_dir: Some(PathBuf::from("/tmp/cache")),
                generated_dir: Some(PathBuf::from("/tmp/gen")),
                genhost: None,
                log_level: LogLevel::Debug,
            })
        );
    }

    #[test]
    fn the_cache_is_in_the_project_unless_it_cannot_be() {
        let root = std::env::temp_dir().join(format!("rustlyn-lsp-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("a project");
        let (workspace, shared) = resolve_cache_dirs(None, &root);
        assert_eq!(workspace, root.join("obj").join(".rustlyn"));
        assert!(!shared.starts_with(&root));
        let ignored = std::fs::read_to_string(workspace.join(".gitignore")).expect("written");
        assert_eq!(ignored, "*\n");

        std::fs::remove_dir_all(root.join("obj")).expect("removed");
        std::fs::write(root.join("obj"), "a file is in the way").expect("written");
        let (workspace, _) = resolve_cache_dirs(None, &root);
        assert_eq!(workspace, default_cache_base().join(hash_root(&root)));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn rejects_unknown_flags() {
        assert!(CliArgs::parse(["--bogus"]).is_err());
        assert!(CliArgs::parse(["--log-level", "verbose"]).is_err());
    }
}
