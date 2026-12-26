//! Single source of truth for URI <-> filesystem path conversion, Windows path
//! normalization, and virtual document URIs (`rustlyn-decompiled://`,
//! `rustlyn-generated://`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::str::FromStr as _;
use std::sync::RwLock;

use lsp_types::Uri;

use crate::cli::fnv1a64;

/// Virtual URI scheme for decompiled .NET metadata assemblies.
pub const DECOMPILED_SCHEME: &str = "rustlyn-decompiled";
/// Virtual URI scheme for source-generated C# documents.
pub const GENERATED_SCHEME: &str = "rustlyn-generated";

/// Canonicalizes a workspace root path once at `initialize`.
///
/// Strips Windows verbatim prefixes (`\\?\` / `\\?\UNC\`) so paths match
/// `.csproj`/`.rsp` entries and produce clean `file:///C:/...` URIs.
#[must_use]
pub fn canonicalize_root(path: &Path) -> PathBuf {
    let resolved = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    normalize_windows_path(&resolved)
}

/// Strips Windows `\\?\` verbatim prefixes and normalizes drive letter casing.
#[must_use]
pub fn normalize_windows_path(path: &Path) -> PathBuf {
    normalize_path_str(&path.to_string_lossy(), cfg!(windows))
}

fn normalize_path_str(raw: &str, is_windows: bool) -> PathBuf {
    if !is_windows {
        return PathBuf::from(raw);
    }
    let stripped = if let Some(rest) = raw.strip_prefix(r"\\?\UNC\") {
        format!(r"\\{rest}")
    } else if let Some(rest) = raw.strip_prefix(r"\\?\") {
        rest.to_owned()
    } else if let Some(rest) = raw.strip_prefix("//?/UNC/") {
        format!(r"\\{}", rest.replace('/', r"\"))
    } else if let Some(rest) = raw.strip_prefix("//?/") {
        rest.replace('/', r"\")
    } else {
        raw.replace('/', r"\")
    };
    let mut normalized = stripped;
    if is_drive_prefix(&normalized) {
        normalized[..1].make_ascii_uppercase();
    }
    // Trim trailing backslash unless it is a drive root like `C:\`.
    while normalized.len() > 3 && normalized.ends_with('\\') {
        normalized.pop();
    }
    PathBuf::from(normalized)
}

fn is_drive_prefix(s: &str) -> bool {
    let bytes = s.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

/// Returns `true` if `uri` belongs to one of `rustlyn-lsp`'s virtual schemes.
#[must_use]
pub fn is_virtual_uri(uri: &str) -> bool {
    is_decompiled_uri(uri) || is_generated_uri(uri)
}

/// Returns `true` if `uri` is a decompiled assembly virtual document (`rustlyn-decompiled://`).
#[must_use]
pub fn is_decompiled_uri(uri: &str) -> bool {
    uri.starts_with("rustlyn-decompiled:")
}

/// Returns `true` if `uri` is a generated C# virtual document (`rustlyn-generated://`).
#[must_use]
pub fn is_generated_uri(uri: &str) -> bool {
    uri.starts_with("rustlyn-generated:")
}

/// Extracts the assembly filename segment from a `rustlyn-decompiled:///...` URI
/// (supporting both `rustlyn-decompiled:///Foo.cs` and disambiguated
/// `rustlyn-decompiled:///<tag>/Foo.cs`).
///
/// Rejects path traversal segments (`..`) and returns `None` for non-decompiled URIs.
#[must_use]
pub fn parse_decompiled_uri_name(uri: &str) -> Option<String> {
    let rest = uri.strip_prefix("rustlyn-decompiled:///")?;
    let path_only = rest.split(['?', '#']).next().unwrap_or(rest);
    let mut last: Option<String> = None;
    for raw_seg in path_only.split('/') {
        if raw_seg.is_empty() {
            continue;
        }
        let seg = percent_decode(raw_seg)?;
        if seg.is_empty()
            || seg == "."
            || seg == ".."
            || seg.contains('/')
            || seg.contains('\\')
            || seg.contains(':')
        {
            return None;
        }
        last = Some(seg);
    }
    last
}

/// Extracts the relative path segments from a `rustlyn-generated:///...` URI.
///
/// Rejects path traversal segments (`..`) and returns `None` for non-generated URIs.
#[must_use]
pub fn parse_generated_uri_relative(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("rustlyn-generated:///")?;
    let path_only = rest.split(['?', '#']).next().unwrap_or(rest);
    let mut rel = PathBuf::new();
    for raw_seg in path_only.split('/') {
        if raw_seg.is_empty() {
            continue;
        }
        let seg = percent_decode(raw_seg)?;
        if seg.is_empty()
            || seg == "."
            || seg == ".."
            || seg.contains('/')
            || seg.contains('\\')
            || seg.contains(':')
        {
            return None;
        }
        rel.push(seg);
    }
    if rel.as_os_str().is_empty() {
        return None;
    }
    Some(rel)
}

/// Converts a filesystem path into a standards-compliant `file://` URI string.
#[must_use]
pub fn path_to_file_uri_string(path: &Path) -> String {
    path_to_file_uri_string_impl(&path.to_string_lossy(), cfg!(windows))
}

fn path_to_file_uri_string_impl(raw: &str, is_windows: bool) -> String {
    if is_windows {
        let normalized = normalize_path_str(raw, true);
        let s = normalized.to_string_lossy().replace('\\', "/");
        if let Some(unc) = s.strip_prefix("//") {
            let split = unc.find('/').unwrap_or(unc.len());
            let (host, rest) = unc.split_at(split);
            let mut out = String::from("file://");
            percent_encode_path_into(host, &mut out);
            percent_encode_path_into(rest, &mut out);
            return out;
        }
        let mut out = String::from("file://");
        if !s.starts_with('/') {
            out.push('/');
        }
        percent_encode_path_into(&s, &mut out);
        out
    } else {
        let mut out = String::from("file://");
        if !raw.starts_with('/') {
            out.push('/');
        }
        percent_encode_path_into(raw, &mut out);
        out
    }
}

/// Converts a filesystem path into an `lsp_types::Uri`.
#[must_use]
pub fn path_to_file_uri(path: &Path) -> Uri {
    parse_uri_or_fallback(&path_to_file_uri_string(path))
}

/// Parses a `file://` URI string into a normalized filesystem `PathBuf`.
///
/// Returns `None` for non-`file` schemes (such as virtual documents).
#[must_use]
pub fn file_uri_to_path(uri: &str) -> Option<PathBuf> {
    file_uri_to_path_impl(uri, cfg!(windows))
}

fn file_uri_to_path_impl(uri: &str, is_windows: bool) -> Option<PathBuf> {
    let scheme_prefix = uri.get(..5)?;
    if !scheme_prefix.eq_ignore_ascii_case("file:") {
        return None;
    }
    let after_scheme = &uri[5..];
    let (host, raw_path) = if let Some(rest) = after_scheme.strip_prefix("//") {
        let slash = rest.find('/')?;
        (&rest[..slash], &rest[slash..])
    } else if after_scheme.starts_with('/') {
        ("", after_scheme)
    } else {
        return None;
    };

    let local = host.is_empty() || host.eq_ignore_ascii_case("localhost");
    let path_only = raw_path.split(['?', '#']).next().unwrap_or(raw_path);
    let decoded = percent_decode(path_only)?;

    if is_windows {
        if !local {
            let host_decoded = percent_decode(host)?;
            let tail = decoded.replace('/', r"\");
            return Some(PathBuf::from(format!(r"\\{host_decoded}{tail}")));
        }
        // `/C:/foo/bar` or `/c:/foo/bar` -> `C:\foo\bar`.
        let trimmed = decoded
            .strip_prefix('/')
            .filter(|s| is_drive_prefix(s))
            .unwrap_or(&decoded);
        return Some(normalize_path_str(trimmed, true));
    }

    if !local {
        return None;
    }
    Some(PathBuf::from(decoded))
}

/// Parses a URI string into `lsp_types::Uri`, escaping if needed.
#[must_use]
pub fn parse_uri_or_fallback(raw: &str) -> Uri {
    Uri::from_str(raw).unwrap_or_else(|_| Uri::from_str("file:///").expect("static URI parses"))
}

/// Percent-encodes a URI path (keeping `/` and drive-letter `:` unescaped).
fn percent_encode_path_into(input: &str, out: &mut String) {
    for (index, byte) in input.bytes().enumerate() {
        let keep = matches!(
            byte,
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' | b'/' | b'!' | b'$' | b'&' | b'\'' | b'(' | b')' | b'*' | b'+' | b',' | b';' | b'=' | b'@'
        ) || (byte == b':' && index <= 2);
        if keep {
            out.push(byte as char);
        } else {
            out.push('%');
            out.push(hex_digit(byte >> 4));
            out.push(hex_digit(byte & 0x0f));
        }
    }
}

/// Percent-encodes a single URI path segment (escaping `/` and `:`).
fn percent_encode_segment(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for byte in input.bytes() {
        let keep = matches!(
            byte,
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~'
        );
        if keep {
            out.push(byte as char);
        } else {
            out.push('%');
            out.push(hex_digit(byte >> 4));
            out.push(hex_digit(byte & 0x0f));
        }
    }
    out
}

const fn hex_digit(nibble: u8) -> char {
    match nibble {
        0..=9 => (b'0' + nibble) as char,
        10..=15 => (b'A' + (nibble - 10)) as char,
        _ => '0',
    }
}

fn from_hex(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

/// Decodes `%XX` sequences into a UTF-8 `String`.
fn percent_decode(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (from_hex(bytes[i + 1]), from_hex(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).ok()
}

/// Case-insensitive comparison key on Windows, exact path string on Unix.
#[must_use]
pub fn path_lookup_key(path: &Path) -> String {
    path_lookup_key_impl(&path.to_string_lossy(), cfg!(windows))
}

fn path_lookup_key_impl(raw: &str, is_windows: bool) -> String {
    if is_windows {
        normalize_path_str(raw, true)
            .to_string_lossy()
            .to_ascii_lowercase()
    } else {
        raw.to_owned()
    }
}

/// Workspace path boundary and Windows case-insensitive path resolution.
#[derive(Debug)]
pub struct WorkspacePaths {
    root: PathBuf,
    root_uri: String,
    root_key: String,
    /// Maps normalized lowercase absolute paths -> exact `PathBuf` stored in
    /// `Semantic::trees` / `ProjectIndex`, so Windows casing differences from
    /// LSP clients never miss in `Session`.
    known_paths: RwLock<HashMap<String, PathBuf>>,
}

impl WorkspacePaths {
    /// Creates a path mapper anchored at `root` (canonicalized once).
    #[must_use]
    pub fn new(root: &Path) -> Self {
        let canonical = canonicalize_root(root);
        let root_uri = path_to_file_uri_string(&canonical);
        let root_key = path_lookup_key(&canonical);
        Self {
            root: canonical,
            root_uri,
            root_key,
            known_paths: RwLock::new(HashMap::new()),
        }
    }

    /// The canonicalized workspace root path passed to `Session::new`.
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// The `file://` URI string of the workspace root.
    #[must_use]
    pub fn root_uri(&self) -> &str {
        &self.root_uri
    }

    /// Replaces the known path lookup table after reindexing or compilation.
    pub fn update_known_paths<I>(&self, paths: I)
    where
        I: IntoIterator<Item = PathBuf>,
    {
        let mut map = HashMap::new();
        for path in paths {
            let abs = if path.is_absolute() {
                path
            } else {
                self.root.join(path)
            };
            map.insert(path_lookup_key(&abs), abs);
        }
        *self
            .known_paths
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = map;
    }

    /// Converts an incoming `file://` URI to the exact absolute `PathBuf`
    /// expected by `rustlyn_ide::Session`.
    #[must_use]
    pub fn uri_to_session_path(&self, uri: &str) -> Option<PathBuf> {
        let path = file_uri_to_path(uri)?;
        Some(self.normalize_session_path(&path))
    }

    /// Normalizes an absolute or workspace-relative path to match `Session`.
    #[must_use]
    pub fn normalize_session_path(&self, path: &Path) -> PathBuf {
        let abs = if path.is_absolute() {
            normalize_windows_path(path)
        } else {
            self.root.join(path)
        };
        let key = path_lookup_key(&abs);
        if let Ok(known) = self.known_paths.read()
            && let Some(exact) = known.get(&key)
        {
            return exact.clone();
        }
        // Re-anchor under `self.root` if it matches case-insensitively on Windows.
        if let Some(rel) = self.relative_to_root(&abs) {
            return self.root.join(rel);
        }
        abs
    }

    /// Returns `path` relative to the workspace root, comparing case-insensitively on Windows.
    #[must_use]
    pub fn relative_to_root(&self, path: &Path) -> Option<PathBuf> {
        relative_to_root_impl(&self.root, &self.root_key, path, cfg!(windows))
    }

    /// Resolves a `Location.path` returned by `Session` (relative for workspace
    /// files, absolute for external DLLs/packages) into an absolute `PathBuf`.
    #[must_use]
    pub fn resolve_location_path(&self, loc_path: &Path) -> PathBuf {
        if loc_path.is_absolute() {
            normalize_windows_path(loc_path)
        } else {
            self.root.join(loc_path)
        }
    }

    /// Returns `true` if `path` lies inside the workspace root.
    #[must_use]
    pub fn contains(&self, path: &Path) -> bool {
        self.relative_to_root(path).is_some()
    }
}

fn relative_to_root_impl(
    root: &Path,
    root_key: &str,
    path: &Path,
    is_windows: bool,
) -> Option<PathBuf> {
    if !is_windows {
        return path.strip_prefix(root).ok().map(Path::to_path_buf);
    }
    let normalized = normalize_path_str(&path.to_string_lossy(), true);
    let path_str = normalized.to_string_lossy();
    let lower = path_str.to_ascii_lowercase();
    if lower == root_key {
        return Some(PathBuf::new());
    }
    let prefix = if root_key.ends_with('\\') {
        root_key.to_owned()
    } else {
        format!(r"{root_key}\")
    };
    if lower.starts_with(&prefix) {
        Some(PathBuf::from(&path_str[prefix.len()..]))
    } else {
        None
    }
}

/// Target behind a virtual document URI.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VirtualTarget {
    /// Decompiled .NET assembly DLL path.
    DecompiledAssembly(PathBuf),
    /// Generated C# file path as stored in `Semantic`.
    GeneratedFile(PathBuf),
}

#[derive(Debug, Default)]
struct VirtualRegistry {
    uri_to_target: HashMap<String, VirtualTarget>,
    decompiled_to_uri: HashMap<PathBuf, String>,
    generated_to_uri: HashMap<PathBuf, String>,
    /// Materialized read-only `file://` URIs when client lacks `textDocumentContent`.
    materialized_to_uri: HashMap<PathBuf, String>,
}

/// Manages virtual URIs (`rustlyn-decompiled://`, `rustlyn-generated://`) and
/// the fallback read-only cache materialization for clients without LSP 3.18
/// `workspace/textDocumentContent`.
#[derive(Debug)]
pub struct VirtualDocs {
    supports_content: bool,
    virtual_cache_dir: PathBuf,
    registry: RwLock<VirtualRegistry>,
}

impl VirtualDocs {
    /// Creates a new virtual document registry.
    #[must_use]
    pub fn new(supports_content: bool, workspace_cache_dir: &Path) -> Self {
        Self {
            supports_content,
            virtual_cache_dir: workspace_cache_dir.join("virtual"),
            registry: RwLock::new(VirtualRegistry::default()),
        }
    }

    /// Returns whether the client supports LSP 3.18 `workspace/textDocumentContent`.
    #[must_use]
    pub const fn supports_content(&self) -> bool {
        self.supports_content
    }

    /// Resolves a virtual URI back to its underlying assembly or generated file.
    #[must_use]
    pub fn resolve(&self, uri: &str) -> Option<VirtualTarget> {
        self.registry
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .uri_to_target
            .get(uri)
            .cloned()
    }

    /// Registers a `rustlyn-decompiled://` URI resolved via `Session::assembly_path`
    /// (for example when a client restores an open decompiled tab across restarts).
    pub fn register_decompiled(&self, uri: &str, dll_path: &Path) {
        let dll = normalize_windows_path(dll_path);
        let mut reg = self
            .registry
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        reg.decompiled_to_uri
            .entry(dll.clone())
            .or_insert_with(|| uri.to_owned());
        reg.uri_to_target
            .entry(uri.to_owned())
            .or_insert(VirtualTarget::DecompiledAssembly(dll));
    }

    /// Registers a `rustlyn-generated://` URI resolved from disk/compilation
    /// (for example when a client restores an open virtual tab across restarts).
    pub fn register_generated(&self, uri: &str, abs_path: &Path) {
        let normalized = normalize_windows_path(abs_path);
        let mut reg = self
            .registry
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        reg.generated_to_uri
            .entry(normalized.clone())
            .or_insert_with(|| uri.to_owned());
        reg.uri_to_target
            .entry(uri.to_owned())
            .or_insert(VirtualTarget::GeneratedFile(normalized));
    }

    /// Registers a decompiled assembly DLL and returns its LSP URI.
    ///
    /// When the client supports `workspace/textDocumentContent`, returns a
    /// `rustlyn-decompiled:///<Assembly>.cs` URI. Otherwise materializes
    /// `decompiled_text` into `<cache-dir>/virtual/decompiled/<Assembly>.cs`
    /// and returns a `file://` URI.
    pub fn uri_for_decompiled<F>(&self, dll_path: &Path, load_text: F) -> Uri
    where
        F: FnOnce() -> Option<String>,
    {
        let dll = normalize_windows_path(dll_path);
        if self.supports_content {
            {
                let reg = self
                    .registry
                    .read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(existing) = reg.decompiled_to_uri.get(&dll) {
                    return parse_uri_or_fallback(existing);
                }
            }
            let stem = dll.file_stem().map_or_else(
                || "Assembly".to_owned(),
                |s| s.to_string_lossy().into_owned(),
            );
            let mut reg = self
                .registry
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(existing) = reg.decompiled_to_uri.get(&dll) {
                return parse_uri_or_fallback(existing);
            }
            let base_uri = format!(
                "{DECOMPILED_SCHEME}:///{}.cs",
                percent_encode_segment(&stem)
            );
            let uri = if reg.uri_to_target.contains_key(&base_uri) {
                let tag = fnv1a64(dll.to_string_lossy().as_bytes()) & 0xffff_ffff;
                format!(
                    "{DECOMPILED_SCHEME}:///{tag:08x}/{}.cs",
                    percent_encode_segment(&stem)
                )
            } else {
                base_uri
            };
            reg.decompiled_to_uri.insert(dll.clone(), uri.clone());
            reg.uri_to_target
                .insert(uri.clone(), VirtualTarget::DecompiledAssembly(dll));
            return parse_uri_or_fallback(&uri);
        }

        // Fallback: materialize a read-only `.cs` file into cache.
        {
            let reg = self
                .registry
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(existing) = reg.materialized_to_uri.get(&dll) {
                return parse_uri_or_fallback(existing);
            }
        }
        let stem = dll.file_stem().map_or_else(
            || "Assembly".to_owned(),
            |s| s.to_string_lossy().into_owned(),
        );
        let tag = fnv1a64(dll.to_string_lossy().as_bytes()) & 0xffff_ffff;
        let out_path = self
            .virtual_cache_dir
            .join("decompiled")
            .join(format!("{stem}_{tag:08x}.cs"));
        if let Some(text) = load_text() {
            write_readonly_cache_file(&out_path, &text);
        }
        let uri_str = path_to_file_uri_string(&out_path);
        let mut reg = self
            .registry
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        reg.materialized_to_uri.insert(dll, uri_str.clone());
        parse_uri_or_fallback(&uri_str)
    }

    /// Registers a generated C# file and returns its LSP URI.
    ///
    /// When the client supports `workspace/textDocumentContent`, returns a
    /// `rustlyn-generated:///...` URI so the editor opens it read-only.
    /// Otherwise returns the real `file://` URI if the file exists on disk, or
    /// materializes an in-memory generated file into `<cache-dir>/virtual/generated/`.
    ///
    /// The URI has the path relative to the first of `roots` it is under.
    pub fn uri_for_generated<F>(&self, roots: &[&Path], abs_path: &Path, load_text: F) -> Uri
    where
        F: FnOnce() -> Option<String>,
    {
        let normalized = normalize_windows_path(abs_path);
        if self.supports_content {
            {
                let reg = self
                    .registry
                    .read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(existing) = reg.generated_to_uri.get(&normalized) {
                    return parse_uri_or_fallback(existing);
                }
            }
            let uri = build_generated_uri(roots, &normalized);
            let mut reg = self
                .registry
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            reg.generated_to_uri.insert(normalized.clone(), uri.clone());
            reg.uri_to_target
                .insert(uri.clone(), VirtualTarget::GeneratedFile(normalized));
            return parse_uri_or_fallback(&uri);
        }

        if normalized.exists() {
            return path_to_file_uri(&normalized);
        }

        // In-memory generated file on a client without `textDocumentContent`.
        let rel = generated_relative_segments(roots, &normalized);
        let mut out_path = self.virtual_cache_dir.join("generated");
        for seg in rel {
            out_path.push(seg);
        }
        if let Some(text) = load_text() {
            write_readonly_cache_file(&out_path, &text);
        }
        path_to_file_uri(&out_path)
    }
}

fn build_generated_uri(roots: &[&Path], abs_path: &Path) -> String {
    let segs = generated_relative_segments(roots, abs_path);
    let mut uri = format!("{GENERATED_SCHEME}://");
    for seg in segs {
        uri.push('/');
        uri.push_str(&percent_encode_segment(&seg));
    }
    uri
}

fn generated_relative_segments(roots: &[&Path], abs_path: &Path) -> Vec<String> {
    let rel = roots
        .iter()
        .find_map(|root| abs_path.strip_prefix(root).ok())
        .unwrap_or(abs_path);
    let segs: Vec<String> = rel
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    if segs.is_empty() {
        vec!["Generated.g.cs".to_owned()]
    } else {
        segs
    }
}

fn write_readonly_cache_file(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    if path.exists() {
        if let Ok(existing) = std::fs::read_to_string(path)
            && existing == text
        {
            return;
        }
        if let Ok(mut perms) = std::fs::metadata(path).map(|m| m.permissions()) {
            #[allow(clippy::permissions_set_readonly_false)]
            perms.set_readonly(false);
            let _ = std::fs::set_permissions(path, perms);
        }
    }
    if std::fs::write(path, text).is_ok()
        && let Ok(mut perms) = std::fs::metadata(path).map(|m| m.permissions())
    {
        perms.set_readonly(true);
        let _ = std::fs::set_permissions(path, perms);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_drive_casing_and_percent_encoded_colon() {
        let a = file_uri_to_path_impl("file:///c%3A/proj/game-client/Assets/Foo.cs", true)
            .expect("parses");
        let b = file_uri_to_path_impl("file:///C:/proj/game-client/Assets/Foo.cs", true)
            .expect("parses");
        assert_eq!(a, PathBuf::from(r"C:\proj\game-client\Assets\Foo.cs"));
        assert_eq!(a, b);

        let emitted = path_to_file_uri_string_impl(r"c:\proj\game-client\Assets\Foo.cs", true);
        assert_eq!(emitted, "file:///C:/proj/game-client/Assets/Foo.cs");
    }

    #[test]
    fn strips_windows_verbatim_prefix() {
        assert_eq!(
            normalize_path_str(r"\\?\c:\proj\game-client\", true),
            PathBuf::from(r"C:\proj\game-client")
        );
        assert_eq!(
            normalize_path_str(r"\\?\UNC\server\share\proj", true),
            PathBuf::from(r"\\server\share\proj")
        );
    }

    #[test]
    fn spaces_and_unicode_round_trip() {
        let windows_path = r"C:\Work Dir\Проект\My File #1.cs";
        let uri = path_to_file_uri_string_impl(windows_path, true);
        assert_eq!(
            uri,
            "file:///C:/Work%20Dir/%D0%9F%D1%80%D0%BE%D0%B5%D0%BA%D1%82/My%20File%20%231.cs"
        );
        let back = file_uri_to_path_impl(&uri, true).expect("round-trips");
        assert_eq!(back, PathBuf::from(windows_path));

        let unix_path = "/tmp/my dir/файл.cs";
        let unix_uri = path_to_file_uri_string_impl(unix_path, false);
        assert_eq!(unix_uri, "file:///tmp/my%20dir/%D1%84%D0%B0%D0%B9%D0%BB.cs");
        let unix_back = file_uri_to_path_impl(&unix_uri, false).expect("round-trips");
        assert_eq!(unix_back, PathBuf::from(unix_path));
    }

    #[test]
    fn windows_case_insensitive_relative_path() {
        let root = PathBuf::from(r"C:\proj\game-client");
        let root_key = path_lookup_key_impl(r"C:\proj\game-client", true);
        let rel = relative_to_root_impl(
            &root,
            &root_key,
            Path::new(r"c:\PROJ\Game-Client\Assets\Scripts\Player.cs"),
            true,
        )
        .expect("under root");
        assert_eq!(rel, PathBuf::from(r"Assets\Scripts\Player.cs"));

        let outside = relative_to_root_impl(&root, &root_key, Path::new(r"D:\Other\File.cs"), true);
        assert!(outside.is_none());
    }

    #[test]
    fn virtual_schemes_round_trip_and_reject_file_conversion() {
        let temp = std::env::temp_dir().join("rustlyn-lsp-uri-test");
        let vdocs = VirtualDocs::new(true, &temp);
        let dll = if cfg!(windows) {
            Path::new(r"C:\Unity\UnityEngine.CoreModule.dll")
        } else {
            Path::new("/unity/UnityEngine.CoreModule.dll")
        };
        let uri = vdocs.uri_for_decompiled(dll, || None);
        assert_eq!(
            uri.as_str(),
            "rustlyn-decompiled:///UnityEngine.CoreModule.cs"
        );
        assert!(is_virtual_uri(uri.as_str()));
        assert!(is_decompiled_uri(uri.as_str()));
        assert!(!is_generated_uri(uri.as_str()));
        assert_eq!(
            parse_decompiled_uri_name(uri.as_str()).as_deref(),
            Some("UnityEngine.CoreModule.cs")
        );
        assert_eq!(
            parse_decompiled_uri_name("rustlyn-decompiled:///deadbeef/Newtonsoft.Json.cs")
                .as_deref(),
            Some("Newtonsoft.Json.cs")
        );
        assert!(parse_decompiled_uri_name("rustlyn-decompiled:///../secret.cs").is_none());
        assert!(file_uri_to_path(uri.as_str()).is_none());
        assert_eq!(
            vdocs.resolve(uri.as_str()),
            Some(VirtualTarget::DecompiledAssembly(normalize_windows_path(
                dll
            )))
        );

        let root = if cfg!(windows) {
            Path::new(r"C:\proj\game-client")
        } else {
            Path::new("/proj/game-client")
        };
        let gen_path = root.join("obj/rustlyn-generated/Assembly-CSharp/Morpeh/Foo.g.cs");
        let place = root.join("obj/rustlyn-generated");
        let gen_uri = vdocs.uri_for_generated(&[&place, root], &gen_path, || None);
        assert_eq!(
            gen_uri.as_str(),
            "rustlyn-generated:///Assembly-CSharp/Morpeh/Foo.g.cs"
        );
        assert!(is_virtual_uri(gen_uri.as_str()));
        assert!(is_generated_uri(gen_uri.as_str()));
        assert!(!is_decompiled_uri(gen_uri.as_str()));
        assert_eq!(
            parse_generated_uri_relative(gen_uri.as_str()),
            Some(
                PathBuf::from("Assembly-CSharp")
                    .join("Morpeh")
                    .join("Foo.g.cs")
            )
        );
        assert!(parse_generated_uri_relative("rustlyn-generated:///../secret.cs").is_none());
        assert_eq!(
            vdocs.resolve(gen_uri.as_str()),
            Some(VirtualTarget::GeneratedFile(normalize_windows_path(
                &gen_path
            )))
        );
    }
}
