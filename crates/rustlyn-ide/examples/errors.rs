//! Compiles a project as an editor does and counts the compiler's errors by
//! code: how far the compilation is from the one the real build makes.
//!
//! ```text
//! cargo run --release -p rustlyn-ide --example errors -- <root> \
//!     [--generators none|builtin] [--folder <dir>] [--top N] [--list CODE]
//! ```
//!
//! `--generators` picks the source generators (`builtin` by default, see
//! `rustlyn_ide::generators`); `--folder <dir>` puts generated code read
//! from `<dir>/<assembly>/…` before them. Errors are counted apart for the
//! project's own files, its packages and the generated files; for each of
//! the most frequent codes the most frequent messages follow, with what
//! quotes them reduced to its first quoted name. `--list CODE` prints every
//! error with that code. Timings go to stderr.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::time::Instant;

use rustlyn_ide::Session;
use rustlyn_ide::generators::{Folder, Generators};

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

/// The message with the first quoted name kept and the rest of the quotes
/// emptied: `The name '_destroy' does not exist…` stays, a type's members
/// fold into one line per member name.
fn shape(message: &str) -> String {
    let mut out = String::new();
    let mut quotes = 0;
    let mut inside = false;
    for c in message.chars() {
        if c == '\'' {
            inside = !inside;
            if inside {
                quotes += 1;
            }
            out.push(c);
            continue;
        }
        if inside && quotes > 1 {
            continue;
        }
        out.push(c);
    }
    out
}

fn main() {
    let mut root = None;
    let mut generators = "builtin".to_string();
    let mut folder = None;
    let mut top = 12usize;
    let mut list = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--generators" => generators = args.next().expect("none or builtin"),
            "--folder" => folder = args.next().map(PathBuf::from),
            "--top" => top = args.next().and_then(|n| n.parse().ok()).unwrap_or(top),
            "--list" => list = args.next(),
            _ => root = Some(PathBuf::from(arg)),
        }
    }
    let root = root.expect("usage: errors <root> [--generators none|builtin] [--folder <dir>]");

    let started = Instant::now();
    let session = Session::new(&root, None, Vec::new());
    let mut chosen = Generators::none();
    if let Some(folder) = &folder {
        chosen = chosen.with(Folder::new(folder));
    }
    if generators == "builtin" {
        chosen = chosen.with(rustlyn_ide::generators::morpeh::Morpeh::default());
    }
    session.set_generators(chosen);
    let mut paths = Vec::new();
    sources_under(&root, &mut paths);
    session.reindex(&paths);
    let compiled = session.compile(&[]);
    let semantic = session.semantic().expect("compiled");
    eprintln!(
        "compiled {} files ({} generated) in {} ms",
        compiled.files,
        semantic.generated_files().len(),
        compiled.milliseconds
    );

    let binding = Instant::now();
    let compilation = semantic.compilation();
    let diagnostics = compilation.semantic_diagnostics();
    eprintln!("bound every body in {:.2?}", binding.elapsed());

    let mut by_code: BTreeMap<String, [usize; 3]> = BTreeMap::new();
    let mut messages: HashMap<String, HashMap<String, usize>> = HashMap::new();
    let mut total = [0usize; 3];
    for entry in &diagnostics {
        if !entry.diagnostic.is_error() {
            continue;
        }
        let path = semantic.path_of(entry.tree);
        let group = match path {
            Some(path) if semantic.is_generated(path) => 2,
            Some(path) if is_package(path) => 1,
            _ => 0,
        };
        let code = entry.diagnostic.code().to_string();
        by_code.entry(code.clone()).or_default()[group] += 1;
        total[group] += 1;
        *messages
            .entry(code.clone())
            .or_default()
            .entry(shape(entry.diagnostic.message()))
            .or_default() += 1;
        if list.as_deref() == Some(code.as_str()) {
            println!("{}", compilation.render(entry));
        }
    }
    println!(
        "errors: {} own, {} packages, {} generated",
        total[0], total[1], total[2]
    );
    let mut codes: Vec<(&String, &[usize; 3])> = by_code.iter().collect();
    codes.sort_by_key(|(_, counts)| std::cmp::Reverse(counts.iter().sum::<usize>()));
    for (code, counts) in &codes {
        println!("{code}\t{}\t{}\t{}", counts[0], counts[1], counts[2]);
    }
    for (code, _) in codes.iter().take(top) {
        let mut shapes: Vec<(&String, &usize)> = messages[*code].iter().collect();
        shapes.sort_by_key(|(_, count)| std::cmp::Reverse(**count));
        println!("--- {code}");
        for (message, count) in shapes.into_iter().take(8) {
            println!("{count:>7}  {message}");
        }
    }
    eprintln!("done in {:.2?}", started.elapsed());
}
