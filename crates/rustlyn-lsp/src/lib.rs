//! `rustlyn-lsp`: Language Server Protocol (LSP 3.17/3.18) server for C#
//! powered by [`rustlyn_ide::Session`].

pub mod caps;
pub mod cli;
pub mod docs;
pub mod genhost;
pub mod handlers;
pub mod log;
pub mod position;
pub mod scheduler;
pub mod state;
pub mod uri;
pub mod workspace_scan;

use std::path::PathBuf;
use std::sync::Arc;

use lsp_server::Connection;
use rustlyn_ide::Session;
use rustlyn_ide::generated_code;
use rustlyn_ide::generators::{Folder, Generators, morpeh::Morpeh};
use serde_json::Value;

use crate::caps::{ClientCaps, SemanticLegend, initialize_result_json};
use crate::cli::{CliArgs, resolve_cache_dirs};
use crate::genhost::discover_genhost_binary;
use crate::state::ServerState;
use crate::uri::{VirtualDocs, WorkspacePaths, file_uri_to_path};

/// Runs the LSP server over `stdin`/`stdout`.
///
/// # Errors
///
/// Returns an error string if the LSP handshake or transport fails.
pub fn run_stdio(args: CliArgs) -> Result<(), String> {
    log::init(args.log_level);
    let (connection, io_threads) = Connection::stdio();
    run_with_connection(connection, args)?;
    io_threads
        .join()
        .map_err(|e| format!("stdio transport error: {e}"))?;
    Ok(())
}

/// Runs the LSP server over an arbitrary [`lsp_server::Connection`] (used by
/// both `--stdio` and integration tests).
///
/// # Errors
///
/// Returns an error string if the `initialize` / `initialized` handshake fails.
pub fn run_with_connection(connection: Connection, args: CliArgs) -> Result<(), String> {
    let (init_id, raw_params) = connection
        .initialize_start()
        .map_err(|e| format!("initialize_start failed: {e}"))?;

    let client_caps = ClientCaps::from_raw_initialize(&raw_params);
    let legend = SemanticLegend::negotiate(
        &client_caps.client_token_types,
        &client_caps.client_token_modifiers,
    );
    let init_result = initialize_result_json(&client_caps, &legend);

    connection
        .initialize_finish(init_id, init_result)
        .map_err(|e| format!("initialize_finish failed: {e}"))?;

    let root = extract_workspace_root(&raw_params);
    let paths = WorkspacePaths::new(&root);
    let (workspace_cache, assembly_cache) =
        resolve_cache_dirs(args.cache_dir.as_deref(), paths.root());

    log_info!(
        "starting rustlyn-lsp for workspace '{}' (cache: '{}')",
        paths.root().display(),
        workspace_cache.display()
    );

    let session = Arc::new(Session::new(
        paths.root(),
        Some(workspace_cache.clone()),
        Vec::new(),
    ));
    let _ = session.share_assembly_cache(assembly_cache);

    let has_host = discover_genhost_binary(args.genhost.as_deref()).is_some();
    let genhost_setup = if let Some(gen_dir) = args.generated_dir {
        log_info!(
            "using external generated-code folder '{}'",
            gen_dir.display()
        );
        session.set_generators(
            Generators::none()
                .with(Folder::new(gen_dir))
                .with(Morpeh::default()),
        );
        None
    } else if !has_host || generated_code::make_home(paths.root()).is_ok() {
        // `rustlyn-ide` reads the generated code in the project by itself, and
        // the generator host keeps it fresh. In a Unity project with real
        // output there, or a host to make it, the emulated generators have
        // nothing to add, and a compile without any does not hold every tree
        // in memory.
        session.trust_generated_code();
        let has_output = || {
            generated_code::places(paths.root())
                .iter()
                .any(|place| dir_has_cs_files(place))
        };
        if generated_code::is_unity(paths.root()) && (has_host || has_output()) {
            session.set_generators(Generators::none());
        }
        Some((generated_code::folder(paths.root()), args.genhost))
    } else {
        let gen_cache_dir = workspace_cache.join("generated");
        session.set_generators(
            Generators::none()
                .with(Folder::new(gen_cache_dir.clone()))
                .with(Morpeh::default()),
        );
        Some((gen_cache_dir, args.genhost))
    };

    let virtual_docs = VirtualDocs::new(client_caps.text_document_content, &workspace_cache);
    let state = Arc::new(ServerState::new(
        session,
        paths,
        virtual_docs,
        client_caps,
        legend,
    ));

    scheduler::run_event_loop(connection, state.clone(), genhost_setup);
    // Not dropped: letting go of a large project's symbols one by one takes
    // seconds, and the process that ends now lets go of them all at once.
    std::mem::forget(state);
    Ok(())
}

fn extract_workspace_root(raw_params: &Value) -> PathBuf {
    if let Some(uri) = raw_params
        .pointer("/workspaceFolders/0/uri")
        .and_then(Value::as_str)
        && let Some(path) = file_uri_to_path(uri)
    {
        return path;
    }
    if let Some(uri) = raw_params.get("rootUri").and_then(Value::as_str)
        && let Some(path) = file_uri_to_path(uri)
    {
        return path;
    }
    if let Some(root_path) = raw_params
        .get("rootPath")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(root_path);
    }
    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

/// Returns `true` if `dir` exists and contains at least one `.cs` file (up to 4 levels deep).
fn dir_has_cs_files(dir: &std::path::Path) -> bool {
    fn walk(path: &std::path::Path, depth: usize) -> bool {
        if depth > 4 {
            return false;
        }
        let Ok(entries) = std::fs::read_dir(path) else {
            return false;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_file() && p.extension().is_some_and(|e| e.eq_ignore_ascii_case("cs")) {
                return true;
            }
            if p.is_dir() && walk(&p, depth + 1) {
                return true;
            }
        }
        false
    }
    dir.is_dir() && walk(dir, 0)
}
