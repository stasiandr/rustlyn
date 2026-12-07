//! Compiles a project and prints what the Morpeh analyzers find in it:
//! RLN2001 a `stash.Get(entity)` of a component the entity's filter does
//! not promise, RLN2002 one the filter excludes, RLN2003–RLN2027 what
//! systems do along their paths and what they could leave to Morpeh (see
//! `docs/analyzer.md`).
//!
//! ```text
//! cargo run --release -p rustlyn-ide --example morpeh -- <root> [--cache <dir>] [--all]
//! ```
//!
//! The project is compiled by a [`Session`], as an editor compiles it, and
//! each file is asked through `Semantic::query`: the way a host program
//! runs rules of its own over a project. With `--cache` the compilation is
//! kept in `<dir>` and the next run starts from it. What is reported is the
//! project's own code, or packages too with `--all`. A summary by id ends
//! the output; timings go to stderr.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Instant;

use rustlyn_ide::Session;

/// The `.cs` files under `dir`, without what a build or Unity generates:
/// the project adds the packages it compiles.
fn sources_under(dir: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().to_string();
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        if kind.is_dir() {
            // Hidden folders hold copies: `.git`, worktrees under `.claude`.
            if name.starts_with('.')
                || matches!(
                    name.as_str(),
                    "Library" | "Temp" | "obj" | "bin" | "Logs" | "node_modules" | "PackageCache"
                )
            {
                continue;
            }
            sources_under(&path, found);
        } else if name.ends_with(".cs") {
            found.push(path);
        }
    }
}

fn is_package(path: &Path) -> bool {
    path.components().any(|part| {
        let part = part.as_os_str().to_string_lossy();
        part == "PackageCache" || part == "Packages"
    })
}

fn main() {
    let mut root = None;
    let mut cache = None;
    let mut all = false;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--all" => all = true,
            "--cache" => cache = args.next().map(PathBuf::from),
            _ => root = Some(PathBuf::from(arg)),
        }
    }
    let root = root.expect("usage: morpeh <root> [--cache <dir>] [--all]");

    let started = Instant::now();
    let session = Session::new(&root, cache.clone(), Vec::new());
    if cache.is_some()
        && let Some(loaded) = session.load_compilation()
    {
        eprintln!("loaded the saved compilation in {} ms", loaded.milliseconds);
    }
    let mut paths = Vec::new();
    sources_under(&root, &mut paths);
    let indexed = session.reindex(&paths);
    eprintln!(
        "indexed {} files ({} parsed) in {:.2?}",
        indexed.files,
        indexed.parsed,
        started.elapsed()
    );
    let compiled = session.compile(&[]);
    eprintln!(
        "{:?}: {} files, {} references, {} in {} ms",
        compiled.kind,
        compiled.files,
        compiled.references,
        if compiled.unchanged {
            "kept"
        } else {
            "compiled"
        },
        compiled.milliseconds
    );
    if cache.is_some() {
        let _ = session.save_compilation();
    }
    eprintln!("ready in {:.2?}", started.elapsed());

    let started = Instant::now();
    let semantic = session.semantic().expect("compiled");
    let files: Vec<PathBuf> = semantic
        .paths()
        .into_iter()
        .filter(|path| all || !is_package(path))
        .map(Path::to_path_buf)
        .collect();
    let mut by_id: BTreeMap<&'static str, usize> = BTreeMap::new();
    for path in &files {
        // Binding recurses as deep as the code nests: on a deep stack.
        let found = rustlyn_ide::deep(|| {
            let Ok(file) = semantic.query(path) else {
                return Vec::new();
            };
            let text = file.text();
            file.analyzer_diagnostics()
                .into_iter()
                .filter(|found| found.id.starts_with("RLN2"))
                .map(|found| {
                    let start = (found.span.start() as usize).min(text.len());
                    let line = text[..start].matches('\n').count() + 1;
                    let source = text.lines().nth(line - 1).unwrap_or("").trim().to_string();
                    (found.id, line, found.message, source)
                })
                .collect::<Vec<_>>()
        });
        for (id, line, message, source) in found {
            println!("{}:{line}: {id} {message}\n    {source}", path.display());
            *by_id.entry(id).or_default() += 1;
        }
    }
    eprintln!(
        "analyzed {} files in {:.2?}",
        files.len(),
        started.elapsed()
    );
    for (id, count) in by_id {
        println!("{id}: {count}");
    }
}
