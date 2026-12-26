//! Shared server state, cancellation tokens, RPC error codes, and conversion helpers.

use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use lsp_server::ResponseError;
use lsp_types::{
    CreateFile, CreateFileOptions, DocumentChangeOperation, DocumentChanges, Location,
    OptionalVersionedTextDocumentIdentifier, Position, RenameFile, RenameFileOptions, ResourceOp,
    TextEdit, Uri, WorkspaceEdit,
};
use rustlyn_ide::session::Changes;
use rustlyn_ide::{Refusal, Session};

use crate::caps::{ClientCaps, SemanticLegend};
use crate::docs::{DocSnapshot, OpenDocs};
use crate::position::{
    LineIndex, crlf_to_lf, file_uses_crlf_on_disk, lf_to_crlf, single_line_range,
};
use crate::uri::{
    VirtualDocs, VirtualTarget, WorkspacePaths, is_decompiled_uri, is_generated_uri,
    is_virtual_uri, normalize_windows_path, parse_decompiled_uri_name,
    parse_generated_uri_relative, parse_uri_or_fallback, path_lookup_key, path_to_file_uri,
};

/// LSP JSON-RPC error codes.
pub const ERR_METHOD_NOT_FOUND: i32 = -32601;
pub const ERR_INVALID_PARAMS: i32 = -32602;
pub const ERR_INTERNAL_ERROR: i32 = -32603;
pub const ERR_REQUEST_CANCELLED: i32 = -32800;
pub const ERR_CONTENT_MODIFIED: i32 = -32801;
pub const ERR_SERVER_CANCELLED: i32 = -32802;
pub const ERR_REQUEST_FAILED: i32 = -32803;

/// Per-request cooperative cancellation flag.
pub type CancelToken = Arc<AtomicBool>;

/// Structured JSON-RPC failure returned by request handlers.
#[derive(Clone, Debug)]
pub enum RpcFailure {
    RequestCancelled,
    ContentModified,
    ServerCancelled(String),
    InvalidParams(String),
    MethodNotFound(String),
    RequestFailed(String),
    InternalError(String),
}

impl RpcFailure {
    /// Converts this failure into an `lsp_server::ResponseError`.
    #[must_use]
    pub fn into_response_error(self) -> ResponseError {
        match self {
            Self::RequestCancelled => ResponseError {
                code: ERR_REQUEST_CANCELLED,
                message: "request cancelled".to_owned(),
                data: None,
            },
            Self::ContentModified => ResponseError {
                code: ERR_CONTENT_MODIFIED,
                message: "document content modified while request was in flight".to_owned(),
                data: None,
            },
            Self::ServerCancelled(message) => ResponseError {
                code: ERR_SERVER_CANCELLED,
                message,
                data: None,
            },
            Self::InvalidParams(message) => ResponseError {
                code: ERR_INVALID_PARAMS,
                message,
                data: None,
            },
            Self::MethodNotFound(message) => ResponseError {
                code: ERR_METHOD_NOT_FOUND,
                message,
                data: None,
            },
            Self::RequestFailed(message) => ResponseError {
                code: ERR_REQUEST_FAILED,
                message,
                data: None,
            },
            Self::InternalError(message) => ResponseError {
                code: ERR_INTERNAL_ERROR,
                message,
                data: None,
            },
        }
    }
}

/// Shared, thread-safe state accessed across all 3 lanes.
#[derive(Debug)]
pub struct ServerState {
    pub session: Arc<Session>,
    pub paths: WorkspacePaths,
    pub virtual_docs: VirtualDocs,
    pub docs: Arc<OpenDocs>,
    pub client_caps: ClientCaps,
    pub legend: SemanticLegend,
    pub compile_gen: AtomicU64,
    /// Where generated code is, a folder for each assembly: see
    /// [`rustlyn_ide::generated_code::places`].
    pub generated_places: Vec<PathBuf>,
}

impl ServerState {
    /// Creates a new shared server state.
    #[must_use]
    pub fn new(
        session: Arc<Session>,
        paths: WorkspacePaths,
        virtual_docs: VirtualDocs,
        client_caps: ClientCaps,
        legend: SemanticLegend,
    ) -> Self {
        Self {
            generated_places: rustlyn_ide::generated_code::places(paths.root()),
            session,
            paths,
            virtual_docs,
            docs: Arc::new(OpenDocs::default()),
            client_caps,
            legend,
            compile_gen: AtomicU64::new(0),
        }
    }

    /// Current monotonic compilation generation.
    #[must_use]
    pub fn compile_gen(&self) -> u64 {
        self.compile_gen.load(Ordering::Acquire)
    }

    /// Bumps the monotonic compilation generation and returns the new value.
    pub fn bump_compile_gen(&self) -> u64 {
        self.compile_gen.fetch_add(1, Ordering::AcqRel) + 1
    }

    /// Refreshes the Windows case-insensitive path table from the current
    /// `Semantic` compilation and `ProjectIndex`.
    pub fn refresh_known_paths(&self) {
        let mut all = Vec::new();
        if let Some(semantic) = self.session.semantic() {
            all.extend(semantic.paths().into_iter().map(Path::to_path_buf));
        }
        let index = self.session.index();
        let root = self.paths.root();
        all.extend(index.files().iter().map(|f| root.join(&f.path)));
        self.paths.update_known_paths(all);
    }

    /// Runs `f` on a deep stack (for C# binding) and catches panics so the LSP
    /// process stays alive.
    pub fn run_deep<R: Send>(&self, f: impl FnOnce() -> R + Send) -> Result<R, RpcFailure> {
        catch_unwind(AssertUnwindSafe(|| rustlyn_ide::deep(f))).map_err(|payload| {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("unknown panic");
            crate::log_error!("panic inside rustlyn-ide: {msg}");
            RpcFailure::InternalError(format!("internal error in rustlyn-ide: {msg}"))
        })
    }

    /// Checks whether the request has been cancelled via `$/cancelRequest`.
    pub fn check_cancelled(&self, cancel: &CancelToken) -> Result<(), RpcFailure> {
        if cancel.load(Ordering::Acquire) {
            Err(RpcFailure::RequestCancelled)
        } else {
            Ok(())
        }
    }

    /// Checks whether an open document's version changed while a request was in flight.
    pub fn check_doc_version(
        &self,
        uri: &str,
        expected_version: Option<i32>,
    ) -> Result<(), RpcFailure> {
        let Some(expected) = expected_version else {
            return Ok(());
        };
        if let Some(current) = self.docs.version(uri)
            && current != expected
        {
            return Err(RpcFailure::ContentModified);
        }
        Ok(())
    }

    /// Checks both cancellation and document version.
    pub fn check_fresh(
        &self,
        cancel: &CancelToken,
        uri: &str,
        expected_version: Option<i32>,
    ) -> Result<(), RpcFailure> {
        self.check_cancelled(cancel)?;
        self.check_doc_version(uri, expected_version)
    }

    /// Adapts `client_text` line endings to match the compiled / on-disk text of
    /// `path` so `rustlyn_ide`'s `Speculation` never sees spurious per-line
    /// mismatches when an LF editor (e.g. CodeMirror) opens a CRLF Windows file.
    ///
    /// Returns `Some(adapted)` when conversion was needed, or `None` when line
    /// endings already match.
    #[must_use]
    pub fn session_text_for(&self, path: &Path, client_text: &str) -> Option<String> {
        let target_crlf = self
            .session
            .semantic()
            .and_then(|s| s.text(path).map(|t| t.contains("\r\n")))
            .or_else(|| file_uses_crlf_on_disk(path))?;

        let client_has_crlf = client_text.contains("\r\n");
        if target_crlf && !client_has_crlf && client_text.contains('\n') {
            Some(lf_to_crlf(client_text))
        } else if !target_crlf && client_has_crlf {
            Some(crlf_to_lf(client_text))
        } else {
            None
        }
    }

    /// Normalizes a `TextEdit.new_text` payload to match the client's buffer
    /// line endings (converts `\r\n` -> `\n` when the client buffer is LF).
    #[must_use]
    pub fn normalize_edit_text(&self, uri: &str, new_text: String) -> String {
        if self.docs.get(uri).is_some_and(|d| d.client_uses_lf) && new_text.contains("\r\n") {
            crlf_to_lf(&new_text)
        } else {
            new_text
        }
    }

    /// Resolves a document snapshot for `uri`: prefers the open buffer (adapted
    /// to compiled/on-disk line endings for `Session`), falls back to
    /// compiled/disk text for unopened `file://` documents.
    pub fn resolve_doc(&self, uri: &str) -> Result<(DocSnapshot, Option<i32>), RpcFailure> {
        if let Some(open) = self.docs.get(uri) {
            let version = open.version;
            let semantic = self.session.semantic();
            let compiled_text = semantic.as_deref().and_then(|s| s.text(&open.path));
            if let Some(adapted) = self.session_text_for(&open.path, &open.text) {
                let matches_compiled = compiled_text.is_some_and(|c| c == adapted.as_str());
                let line_index = Arc::new(LineIndex::new(&adapted));
                return Ok((
                    DocSnapshot {
                        uri: open.uri,
                        path: open.path,
                        version,
                        text: Arc::from(adapted),
                        line_index,
                        client_uses_lf: open.client_uses_lf,
                        matches_compiled,
                    },
                    Some(version),
                ));
            }
            let matches_compiled = compiled_text.is_some_and(|c| c == &*open.text);
            return Ok((
                DocSnapshot {
                    matches_compiled,
                    ..open
                },
                Some(version),
            ));
        }
        if is_virtual_uri(uri) {
            let Some(path) = self.resolve_generated_path(uri) else {
                return Err(RpcFailure::InvalidParams(format!(
                    "document is virtual: {uri}"
                )));
            };
            let semantic = self.session.semantic();
            let (text, matches_compiled) = match semantic.as_deref().and_then(|s| s.text(&path)) {
                Some(compiled) => (compiled.to_owned(), true),
                None => (
                    std::fs::read_to_string(&path).ok().ok_or_else(|| {
                        RpcFailure::InvalidParams(format!(
                            "generated file not found: {}",
                            path.display()
                        ))
                    })?,
                    false,
                ),
            };
            let client_uses_lf = !text.contains("\r\n");
            let line_index = Arc::new(LineIndex::new(&text));
            return Ok((
                DocSnapshot {
                    uri: uri.to_owned(),
                    path,
                    version: 0,
                    text: Arc::from(text),
                    line_index,
                    client_uses_lf,
                    matches_compiled,
                },
                None,
            ));
        }
        let path = self
            .paths
            .uri_to_session_path(uri)
            .ok_or_else(|| RpcFailure::InvalidParams(format!("unsupported URI: {uri}")))?;
        let semantic = self.session.semantic();
        let (text, matches_compiled) = match semantic.as_deref().and_then(|s| s.text(&path)) {
            Some(compiled) => (compiled.to_owned(), true),
            None => (
                std::fs::read_to_string(&path).ok().ok_or_else(|| {
                    RpcFailure::InvalidParams(format!("file not found: {}", path.display()))
                })?,
                false,
            ),
        };
        let client_uses_lf = !text.contains("\r\n");
        let line_index = Arc::new(LineIndex::new(&text));
        Ok((
            DocSnapshot {
                uri: uri.to_owned(),
                path,
                version: 0,
                text: Arc::from(text),
                line_index,
                client_uses_lf,
                matches_compiled,
            },
            None,
        ))
    }

    /// Resolves a `rustlyn-decompiled://` virtual URI to its underlying `.dll` path,
    /// falling back to `Session::assembly_path` when a client reopens a persisted
    /// decompiled tab after server restart.
    #[must_use]
    pub fn resolve_decompiled_path(&self, uri: &str) -> Option<PathBuf> {
        if let Some(target) = self.virtual_docs.resolve(uri) {
            return match target {
                VirtualTarget::DecompiledAssembly(dll_path) => Some(dll_path),
                VirtualTarget::GeneratedFile(_) => None,
            };
        }
        if !is_decompiled_uri(uri) {
            return None;
        }
        let name = parse_decompiled_uri_name(uri)?;
        let dll_path = self.session.assembly_path(&name)?;
        self.virtual_docs.register_decompiled(uri, &dll_path);
        Some(dll_path)
    }

    /// Resolves a `rustlyn-decompiled://` URI + LSP position into `(dll_path, utf16_offset)`
    /// inside the cached `AssemblySurface::text`.
    pub fn decompiled_offset(
        &self,
        uri: &str,
        pos: Position,
    ) -> Result<Option<(PathBuf, u32)>, RpcFailure> {
        let Some(dll_path) = self.resolve_decompiled_path(uri) else {
            if self.session.semantic().is_none() {
                return Err(RpcFailure::ServerCancelled(
                    "workspace compilation not ready yet".to_owned(),
                ));
            }
            return Ok(None);
        };
        let res = self.run_deep(|| self.session.assembly(&dll_path))?;
        match res {
            Ok(surface) => {
                let offset = LineIndex::new(&surface.text).position_to_utf16(&surface.text, pos);
                Ok(Some((dll_path, offset)))
            }
            Err(refusal) => match Self::refusal_to_retryable(&refusal) {
                Some(err) => Err(err),
                None => Ok(None),
            },
        }
    }

    /// Resolves a `rustlyn-generated://` virtual URI to its underlying compiled
    /// or generated `.cs` file path, rejecting non-`.cs` paths, unknown files,
    /// and symlinks escaping the allowed generated roots.
    #[must_use]
    pub fn resolve_generated_path(&self, uri: &str) -> Option<PathBuf> {
        if let Some(target) = self.virtual_docs.resolve(uri) {
            return match target {
                VirtualTarget::GeneratedFile(path) => {
                    let norm = self.paths.normalize_session_path(&path);
                    self.is_allowed_generated_path(&norm).then_some(norm)
                }
                VirtualTarget::DecompiledAssembly(_) => None,
            };
        }
        if !is_generated_uri(uri) {
            return None;
        }
        let rel = parse_generated_uri_relative(uri)?;
        if !is_csharp_extension(&rel) {
            return None;
        }
        let semantic = self.session.semantic();
        for allowed_root in self.generated_roots() {
            let norm = self.paths.normalize_session_path(&allowed_root.join(&rel));
            if !self.is_allowed_generated_candidate(&norm, allowed_root, semantic.as_deref()) {
                continue;
            }
            self.virtual_docs.register_generated(uri, &norm);
            return Some(norm);
        }
        None
    }

    /// Reads the text of a validated generated `.cs` document, checking the
    /// compiled snapshot first and enforcing extension and root containment
    /// before touching the filesystem.
    #[must_use]
    pub fn read_generated_text(&self, path: &Path) -> Option<String> {
        let norm = self.paths.normalize_session_path(path);
        if !self.is_allowed_generated_path(&norm) {
            return None;
        }
        if let Some(text) = self
            .session
            .semantic()
            .and_then(|s| s.text(&norm).map(str::to_owned))
        {
            return Some(text);
        }
        std::fs::read_to_string(&norm).ok()
    }

    fn is_allowed_generated_candidate(
        &self,
        path: &Path,
        allowed_root: &Path,
        semantic: Option<&rustlyn_ide::semantic::Semantic>,
    ) -> bool {
        if !is_csharp_extension(path) || !is_within_allowed_root(path, allowed_root) {
            return false;
        }
        if semantic.is_some_and(|s| s.is_generated(path)) {
            return true;
        }
        let is_dedicated_gen_dir = allowed_root != self.paths.root();
        is_dedicated_gen_dir
            && (semantic.is_some_and(|s| s.text(path).is_some())
                || (self.session.is_generated(path) && path.is_file()))
    }

    fn is_allowed_generated_path(&self, path: &Path) -> bool {
        let semantic = self.session.semantic();
        self.generated_roots()
            .any(|allowed| self.is_allowed_generated_candidate(path, allowed, semantic.as_deref()))
    }

    /// What the path of a generated document is relative to: a place of
    /// generated code, or else the workspace.
    fn generated_roots(&self) -> impl Iterator<Item = &Path> {
        self.generated_places
            .iter()
            .map(PathBuf::as_path)
            .chain([self.paths.root()])
    }

    /// Whether `path` is in a place of generated code.
    #[must_use]
    pub fn is_in_generated_place(&self, path: &Path) -> bool {
        let path = path_lookup_key(path);
        self.generated_places
            .iter()
            .any(|place| Path::new(&path).starts_with(path_lookup_key(place)))
    }

    /// Converts a `rustlyn_ide::Location` into an LSP `Location`, routing
    /// assemblies and generated files through `VirtualDocs`.
    #[must_use]
    pub fn location_to_lsp(&self, loc: &rustlyn_ide::Location) -> Location {
        let uri = self.uri_for_session_path(&loc.path);
        Location {
            uri,
            range: single_line_range(loc.line, loc.character, loc.length),
        }
    }

    /// Resolves a path returned by `Session` (relative workspace path, generated
    /// path, or `.dll` path) into its LSP `Uri`.
    #[must_use]
    pub fn uri_for_session_path(&self, loc_path: &Path) -> Uri {
        // Decompiled metadata assembly (.dll).
        if loc_path
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("dll"))
        {
            let session = &self.session;
            return self.virtual_docs.uri_for_decompiled(loc_path, || {
                session.assembly(loc_path).ok().map(|s| s.text.clone())
            });
        }

        let abs = self.paths.resolve_location_path(loc_path);
        let is_gen = self.session.is_generated(&abs)
            || self
                .session
                .semantic()
                .is_some_and(|s| s.is_generated(&abs));
        if is_gen {
            let session = &self.session;
            let abs_clone = abs.clone();
            return self.virtual_docs.uri_for_generated(
                &self.generated_roots().collect::<Vec<_>>(),
                &abs,
                || {
                    session
                        .semantic()
                        .and_then(|s| s.text(&abs_clone).map(str::to_owned))
                        .or_else(|| std::fs::read_to_string(&abs_clone).ok())
                },
            );
        }

        path_to_file_uri(&abs)
    }

    /// Maps a `Refusal` to an `RpcFailure` when a request requires compilation/indexing.
    #[must_use]
    pub fn refusal_to_retryable(refusal: &Refusal) -> Option<RpcFailure> {
        match refusal {
            Refusal::NotCompiled => Some(RpcFailure::ServerCancelled(
                "workspace compilation not ready yet".to_owned(),
            )),
            Refusal::NotIndexed => Some(RpcFailure::ServerCancelled(
                "workspace index not ready yet".to_owned(),
            )),
            Refusal::Cancelled => Some(RpcFailure::RequestCancelled),
            _ => None,
        }
    }

    /// Converts `rustlyn_ide::session::Changes` into an LSP `WorkspaceEdit`.
    #[must_use]
    pub fn changes_to_workspace_edit(
        &self,
        asked_path: &Path,
        asked_text: &str,
        changes: &Changes,
    ) -> WorkspaceEdit {
        // Group edits by normalized absolute path.
        let mut by_file: HashMap<PathBuf, Vec<&rustlyn_ide::session::Change>> = HashMap::new();
        for change in &changes.changes {
            let abs = self.paths.normalize_session_path(&change.path);
            by_file.entry(abs).or_default().push(change);
        }

        let semantic = self.session.semantic();
        let mut file_edits: Vec<(PathBuf, Uri, bool, Vec<TextEdit>)> =
            Vec::with_capacity(by_file.len());
        let mut sorted_paths: Vec<PathBuf> = by_file.keys().cloned().collect();
        sorted_paths.sort();

        for abs in sorted_paths {
            let list = &by_file[&abs];
            let open_doc = self.docs.get_by_path(&abs);
            let uri = open_doc
                .as_ref()
                .map_or_else(|| path_to_file_uri(&abs), |d| parse_uri_or_fallback(&d.uri));
            let is_new = !abs.exists()
                && open_doc.is_none()
                && semantic.as_ref().is_none_or(|s| s.text(&abs).is_none());

            let text_owned;
            let text_ref: &str = if abs == asked_path {
                asked_text
            } else if let Some(open) = open_doc.as_ref() {
                text_owned = self
                    .session_text_for(&abs, &open.text)
                    .unwrap_or_else(|| open.text.to_string());
                &text_owned
            } else if let Some(compiled) = semantic.as_ref().and_then(|s| s.text(&abs)) {
                text_owned = compiled.to_owned();
                &text_owned
            } else {
                text_owned = std::fs::read_to_string(&abs).unwrap_or_default();
                &text_owned
            };

            let line_index = LineIndex::new(text_ref);
            let edits: Vec<TextEdit> = list
                .iter()
                .map(|c| TextEdit {
                    range: line_index.utf16_span_to_range(c.start, c.length),
                    new_text: self.normalize_edit_text(uri.as_str(), c.text.clone()),
                })
                .collect();

            file_edits.push((abs, uri, is_new, edits));
        }

        let needs_doc_changes = self.client_caps.workspace_edit_document_changes
            && ((!changes.renames.is_empty() && self.client_caps.workspace_edit_rename_resource)
                || (file_edits.iter().any(|(_, _, is_new, _)| *is_new)
                    && self.client_caps.workspace_edit_create_resource));

        if needs_doc_changes {
            let mut ops: Vec<DocumentChangeOperation> = Vec::new();
            for (abs, uri, is_new, edits) in file_edits {
                if is_new && self.client_caps.workspace_edit_create_resource {
                    ops.push(DocumentChangeOperation::Op(ResourceOp::Create(
                        CreateFile {
                            uri: uri.clone(),
                            options: Some(CreateFileOptions {
                                overwrite: Some(false),
                                ignore_if_exists: Some(true),
                            }),
                            annotation_id: None,
                        },
                    )));
                }
                let version = self.docs.version_by_path(&abs);
                ops.push(DocumentChangeOperation::Edit(lsp_types::TextDocumentEdit {
                    text_document: OptionalVersionedTextDocumentIdentifier { uri, version },
                    edits: edits.into_iter().map(lsp_types::OneOf::Left).collect(),
                }));
            }
            if self.client_caps.workspace_edit_rename_resource {
                for (from, to) in &changes.renames {
                    let old_uri = path_to_file_uri(&self.paths.normalize_session_path(from));
                    let new_uri = path_to_file_uri(&self.paths.normalize_session_path(to));
                    ops.push(DocumentChangeOperation::Op(ResourceOp::Rename(
                        RenameFile {
                            old_uri,
                            new_uri,
                            options: Some(RenameFileOptions {
                                overwrite: Some(false),
                                ignore_if_exists: Some(false),
                            }),
                            annotation_id: None,
                        },
                    )));
                }
            }
            return WorkspaceEdit {
                changes: None,
                document_changes: Some(DocumentChanges::Operations(ops)),
                change_annotations: None,
            };
        }

        #[allow(clippy::mutable_key_type)] // required by `lsp_types::WorkspaceEdit::changes`
        let map: HashMap<Uri, Vec<TextEdit>> = file_edits
            .into_iter()
            .map(|(_, uri, _, edits)| (uri, edits))
            .collect();
        WorkspaceEdit {
            changes: Some(map),
            document_changes: None,
            change_annotations: None,
        }
    }
}

fn is_csharp_extension(path: &Path) -> bool {
    path.extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("cs"))
}

fn is_within_allowed_root(candidate: &Path, allowed_root: &Path) -> bool {
    if candidate.exists() {
        let Ok(canon_candidate) = std::fs::canonicalize(candidate) else {
            return false;
        };
        let Ok(canon_root) = std::fs::canonicalize(allowed_root) else {
            return false;
        };
        let c_norm = normalize_windows_path(&canon_candidate);
        let r_norm = normalize_windows_path(&canon_root);
        let c_key = path_lookup_key(&c_norm);
        let r_key = path_lookup_key(&r_norm);
        return Path::new(&c_key).starts_with(Path::new(&r_key));
    }
    let c_norm = normalize_windows_path(candidate);
    let r_norm = normalize_windows_path(allowed_root);
    let c_key = path_lookup_key(&c_norm);
    let r_key = path_lookup_key(&r_norm);
    Path::new(&c_key).starts_with(Path::new(&r_key))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustlyn_ide::session::Change;

    fn temp_workspace(tag: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("rustlyn-lsp-state-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp workspace");
        dir
    }

    fn make_test_state(root: &Path) -> ServerState {
        let session = Arc::new(Session::new(root, None, Vec::new()));
        let paths = WorkspacePaths::new(root);
        let virtual_docs = VirtualDocs::new(true, &root.join(".cache"));
        let caps = ClientCaps::from_raw_initialize(&serde_json::json!({}));
        let legend = SemanticLegend::negotiate(&[], &[]);
        ServerState::new(session, paths, virtual_docs, caps, legend)
    }

    #[test]
    fn generated_uri_rejects_arbitrary_files_and_non_cs_extensions() {
        let root = temp_workspace("gen-guard");
        let outside = temp_workspace("gen-outside");
        let outside_cs = outside.join("Escape.cs");
        std::fs::write(&outside_cs, "class Escape {}").expect("write outside cs");
        let secret = root.join("secret.txt");
        std::fs::write(&secret, "TOP_SECRET").expect("write secret");
        let dot_env = root.join(".env");
        std::fs::write(&dot_env, "KEY=VAL").expect("write .env");
        let regular_cs = root.join("Regular.cs");
        std::fs::write(&regular_cs, "class Regular {}").expect("write cs");

        let state = make_test_state(&root);

        assert_eq!(
            state.resolve_generated_path("rustlyn-generated:///.env"),
            None
        );
        assert_eq!(
            state.resolve_generated_path("rustlyn-generated:///secret.txt"),
            None
        );
        assert_eq!(
            state.resolve_generated_path("rustlyn-generated:///Regular.cs"),
            None,
            "regular non-generated .cs file must not be exposed"
        );
        assert_eq!(state.read_generated_text(&dot_env), None);
        assert_eq!(state.read_generated_text(&regular_cs), None);
        assert!(!is_within_allowed_root(&outside_cs, &root));

        // Even if someone registers a non-.cs path manually, read_generated_text blocks it.
        state
            .virtual_docs
            .register_generated("rustlyn-generated:///evil.env", &dot_env);
        assert_eq!(
            state.resolve_generated_path("rustlyn-generated:///evil.env"),
            None
        );

        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&outside);
    }

    #[test]
    fn changes_to_workspace_edit_matches_percent_encoded_open_doc() {
        let root = temp_workspace("ws-edit-uri");
        let file = root.join("Other.cs");
        std::fs::write(&file, "class Other {\r\n    int X;\r\n}\r\n").expect("write Other.cs");

        let state = make_test_state(&root);
        let client_uri = if cfg!(windows) {
            let s = path_to_file_uri(&file).to_string();
            s.replacen(":/", "%3A/", 1).to_ascii_lowercase()
        } else {
            path_to_file_uri(&file).to_string()
        };
        let client_uri = if cfg!(windows) {
            // Keep path casing matching `file` so only drive/colon encoding differs.
            let raw = normalize_windows_path(&file)
                .to_string_lossy()
                .replace('\\', "/");
            format!("file:///{}", raw.replacen(":/", "%3A/", 1)).replacen(
                &raw[..1],
                &raw[..1].to_ascii_lowercase(),
                1,
            )
        } else {
            client_uri
        };
        state.docs.open(
            client_uri.clone(),
            normalize_windows_path(&file),
            7,
            "class Other {\n    int X;\n}\n".to_owned(),
        );

        let edit = state.changes_to_workspace_edit(
            &root.join("Asked.cs"),
            "",
            &Changes {
                changes: vec![Change {
                    path: file.clone(),
                    start: 0,
                    length: 0,
                    text: "// header\r\n".to_owned(),
                }],
                renames: Vec::new(),
            },
        );
        #[allow(clippy::mutable_key_type)] // required by `lsp_types::WorkspaceEdit::changes`
        let changes = edit.changes.expect("changes map");
        let (uri, edits) = changes.iter().next().expect("one file edit");
        assert_eq!(uri.as_str(), client_uri);
        assert_eq!(edits[0].new_text, "// header\n");

        let _ = std::fs::remove_dir_all(&root);
    }
}
