//! Source that generators would have written.
//!
//! A C# build runs source generators: code that reads the program and adds
//! files to it before it is compiled. Unity runs them too, and leaves what
//! they wrote in `Temp/GeneratedCode` or wherever `-generatedfilesout:`
//! points, which [`crate::project`] picks up. Where nothing was left — a
//! Unity that does not write it out, a fresh clone, an assembly Unity has not
//! compiled yet — the members those files declare are missing, and every
//! body that uses one is full of errors.
//!
//! Rustlyn does not run the generators themselves: they are .NET assemblies
//! written against Roslyn's object model, and running one means running
//! Roslyn over the whole program. What it has instead is this extension
//! point: a [`SourceGenerator`] reads the parsed files of the compilation and
//! returns source to add to it, the way a Roslyn generator does. The
//! compiler then compiles that source with the rest, into the assembly the
//! generator named. Rustlyn brings one, [`morpeh::Morpeh`], which writes
//! what Morpeh's generator writes; a host program adds its own for the
//! generators of the project it works on.
//!
//! ```no_run
//! use rustlyn_ide::generators::{GeneratedSource, GeneratorInput, Generators, SourceGenerator};
//!
//! /// `[Registry] partial class X` gets a `static int Count`.
//! struct Registry;
//!
//! impl SourceGenerator for Registry {
//!     fn name(&self) -> &str {
//!         "Registry"
//!     }
//!
//!     fn generate(&self, input: &GeneratorInput<'_>) -> Vec<GeneratedSource> {
//!         let mut out = Vec::new();
//!         for file in input.files() {
//!             for declaration in rustlyn_ide::generators::syntax::type_declarations(&file.tree.root()) {
//!                 if !declaration.has_attribute("Registry", &["Game"]) {
//!                     continue;
//!                 }
//!                 let shell = declaration.reopen(&file.tree.root(), &[]);
//!                 out.push(GeneratedSource {
//!                     assembly: file.assembly,
//!                     hint: format!("{}.registry.cs", declaration.name),
//!                     text: shell.wrap("public static int Count;\n"),
//!                 });
//!             }
//!         }
//!         out
//!     }
//! }
//!
//! # fn host(session: &rustlyn_ide::Session) {
//! session.set_generators(Generators::builtin().with(Registry));
//! session.compile(&[]);
//! # }
//! ```
//!
//! What a generator gets is syntax: every file of the compilation, parsed
//! with the preprocessor symbols of the assembly it goes into, so code under
//! an `#if` that is off is not there. Generators run before anything is
//! declared, which is what lets them be cheap; the price is that a name is
//! only what is written. The usual way around that is to write the generated
//! part of a type where the user's part is, with that file's `using`
//! directives ([`syntax::TypeDeclaration::reopen`]): a type name copied from
//! the user's file then means there what it meant in the file.
//!
//! The generated files are given paths under [`Generation::output`] that
//! nothing writes to disk: they are compiled, can be asked about by path
//! like any other file of the compilation, and [`crate::Session::is_generated`]
//! is true for them.
//!
//! A generator runs for an assembly only when the build left no generated
//! code of its own for it: where Unity wrote its generators' output, that
//! output is what is compiled, and an emulation of the same generator would
//! declare everything twice.

pub mod morpeh;
pub(crate) mod skeleton;
pub mod syntax;

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use rustlyn_syntax::SyntaxTree;

use crate::project::Project;

/// One file of the compilation, as a generator sees it.
#[derive(Clone, Copy)]
pub struct InputFile<'a> {
    pub path: &'a Path,
    /// Parsed with the symbols of the assembly it goes into.
    pub tree: &'a SyntaxTree,
    /// Which of the project's assemblies it goes into (see
    /// [`Project::owners_of`]); `u16::MAX` where nothing says, which is the
    /// one assembly of a project that does not name its assemblies.
    pub assembly: u16,
}

impl std::fmt::Debug for InputFile<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("InputFile")
            .field("path", &self.path)
            .field("assembly", &self.assembly)
            .finish_non_exhaustive()
    }
}

/// What every generator is given: all the files of the compilation, with
/// the assembly each goes into.
///
/// A Roslyn generator runs once for each assembly and sees the others only
/// as references; here it runs once for the whole compilation, sees every
/// file, and says which assembly each file it writes goes into, usually the
/// assembly of the file that asked for it.
#[derive(Debug)]
pub struct GeneratorInput<'a> {
    files: Vec<InputFile<'a>>,
    project: &'a Project,
}

impl<'a> GeneratorInput<'a> {
    /// The input over `files`, of `project`.
    #[must_use]
    pub fn new(files: Vec<InputFile<'a>>, project: &'a Project) -> Self {
        Self { files, project }
    }

    #[must_use]
    pub fn files(&self) -> &[InputFile<'a>] {
        &self.files
    }

    /// The name of assembly `assembly`, `None` for `u16::MAX` and for one
    /// the project does not have.
    #[must_use]
    pub fn assembly_name(&self, assembly: u16) -> Option<&str> {
        self.project
            .assemblies
            .get(usize::from(assembly))
            .map(String::as_str)
    }

    /// Whether `symbol` is defined where the files of `assembly` are
    /// compiled: what a Roslyn generator reads from the parse options.
    #[must_use]
    pub fn is_defined(&self, assembly: u16, symbol: &str) -> bool {
        self.project
            .parse_options(assembly)
            .preprocessor_symbols
            .iter()
            .any(|defined| defined == symbol)
    }
}

/// A file a generator wrote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedSource {
    /// Which assembly it goes into, as [`InputFile::assembly`].
    pub assembly: u16,
    /// Its name, unique among what this generator writes for the assembly;
    /// it ends the file's path. Two with the same name are both kept.
    pub hint: String,
    pub text: String,
}

/// Something that adds source to a compilation, as a Roslyn source
/// generator does. See the [module](self) documentation.
pub trait SourceGenerator: Send + Sync {
    /// A name that stays the same between runs: a folder of the generated
    /// files' paths, and part of what says a compilation kept from before
    /// is still the one these generators would give.
    fn name(&self) -> &str;

    /// Raised when the same input gives different output than it did:
    /// a compilation kept from an earlier version is compiled again.
    fn version(&self) -> u32 {
        0
    }

    /// What, besides the files of the compilation, its output depends on,
    /// as a short string that changes when that does: [`Folder`] says how
    /// many files it has and when the newest changed. A compilation made
    /// when it was different is compiled again.
    fn state(&self) -> String {
        String::new()
    }

    /// Whether it reads more of a file than what it declares: anything
    /// inside a method. One that does not is shown each file with its
    /// blocks emptied and without comments, which is far less to parse for
    /// a large project, and nothing at all after an edit inside a method.
    fn reads_bodies(&self) -> bool {
        true
    }

    /// The files to add. It must give the same output for the same input:
    /// the output is compared with the last compilation's, not trusted.
    fn generate(&self, input: &GeneratorInput<'_>) -> Vec<GeneratedSource>;

    /// The assemblies for which what this generator writes is everything
    /// every generator would: the generators after it write nothing for
    /// them. [`Folder`] says so for each assembly it has files of, so that
    /// an emulation after it fills only the gaps.
    fn complete_for(&self, input: &GeneratorInput<'_>) -> HashSet<u16> {
        let _ = input;
        HashSet::new()
    }
}

/// Generated code a build wrote out before, read from a folder: what the
/// real generators wrote, as fresh as the build that wrote it.
///
/// The folder has one folder per assembly, named as the assembly, with the
/// `.cs` files under it at any depth: the layout of Unity's
/// `Temp/GeneratedCode`, and of `csc -generatedfilesout:` run for each
/// assembly into a folder of its name. A host that keeps a copy of what
/// Unity last generated (Unity deletes `Temp/` when it quits) hands it
/// over this way. For each assembly it has files of, it is taken as all
/// there is ([`SourceGenerator::complete_for`]).
#[derive(Clone, Debug)]
pub struct Folder {
    root: PathBuf,
}

impl Folder {
    #[must_use]
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    /// The `.cs` files of each assembly of `input` the folder has, by index.
    fn files(&self, input: &GeneratorInput<'_>) -> Vec<(u16, PathBuf)> {
        let mut found = Vec::new();
        for (index, name) in input.project.assemblies.iter().enumerate() {
            let Ok(index) = u16::try_from(index) else {
                continue;
            };
            let mut files = Vec::new();
            crate::project::files_under(&self.root.join(name), &mut files);
            files.retain(|path| path.extension().is_some_and(|extension| extension == "cs"));
            files.sort();
            found.extend(files.into_iter().map(|path| (index, path)));
        }
        found
    }
}

impl SourceGenerator for Folder {
    fn name(&self) -> &str {
        "Folder"
    }

    fn reads_bodies(&self) -> bool {
        false
    }

    fn state(&self) -> String {
        let mut files = Vec::new();
        crate::project::files_under(&self.root, &mut files);
        let mut length = 0u64;
        let mut newest = 0u128;
        for file in &files {
            if let Ok(metadata) = std::fs::metadata(file) {
                length = length.wrapping_add(metadata.len());
                let modified = metadata
                    .modified()
                    .ok()
                    .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
                    .map_or(0, |since| since.as_nanos());
                newest = newest.max(modified);
            }
        }
        format!("{}:{length}:{newest}", files.len())
    }

    fn generate(&self, input: &GeneratorInput<'_>) -> Vec<GeneratedSource> {
        self.files(input)
            .into_iter()
            .filter_map(|(assembly, path)| {
                let bytes = std::fs::read(&path).ok()?;
                let text = crate::document::Document::from_bytes(
                    &path,
                    &bytes,
                    crate::fingerprint::Fingerprint::of_bytes(&bytes),
                    0,
                )
                .text()
                .to_owned();
                let name = input.assembly_name(assembly)?;
                let hint = path
                    .strip_prefix(self.root.join(name))
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/");
                Some(GeneratedSource {
                    assembly,
                    hint,
                    text,
                })
            })
            .collect()
    }

    fn complete_for(&self, input: &GeneratorInput<'_>) -> HashSet<u16> {
        self.files(input)
            .into_iter()
            .map(|(assembly, _)| assembly)
            .collect()
    }
}

/// The generators a compilation runs, in order.
#[derive(Clone, Default)]
pub struct Generators {
    list: Vec<Arc<dyn SourceGenerator>>,
}

impl std::fmt::Debug for Generators {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.fingerprint()).finish()
    }
}

impl Generators {
    /// None at all: the compilation is the files.
    #[must_use]
    pub fn none() -> Self {
        Self::default()
    }

    /// What Rustlyn brings: [`morpeh::Morpeh`]. Each writes nothing for a
    /// program that does not use what it serves.
    #[must_use]
    pub fn builtin() -> Self {
        Self::none().with(morpeh::Morpeh::default())
    }

    /// These and `generator` after them.
    #[must_use]
    pub fn with(mut self, generator: impl SourceGenerator + 'static) -> Self {
        self.list.push(Arc::new(generator));
        self
    }

    /// These and `generator`, already shared, after them.
    #[must_use]
    pub fn with_shared(mut self, generator: Arc<dyn SourceGenerator>) -> Self {
        self.list.push(generator);
        self
    }

    /// These without the one named `name`.
    #[must_use]
    pub fn without(mut self, name: &str) -> Self {
        self.list.retain(|generator| generator.name() != name);
        self
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    /// Each generator's name, version and [`SourceGenerator::state`],
    /// `Morpeh@1`: what a compilation records it was made with.
    #[must_use]
    pub fn fingerprint(&self) -> Vec<String> {
        self.list
            .iter()
            .map(|generator| {
                let state = generator.state();
                if state.is_empty() {
                    format!("{}@{}", generator.name(), generator.version())
                } else {
                    format!("{}@{}#{state}", generator.name(), generator.version())
                }
            })
            .collect()
    }

    /// Whether one of them reads what is inside methods.
    pub(crate) fn read_bodies(&self) -> bool {
        self.list.iter().any(|generator| generator.reads_bodies())
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &Arc<dyn SourceGenerator>> {
        self.list.iter()
    }
}

/// How a compilation runs its generators: which, where their files are
/// said to be, and for which assemblies not at all.
#[derive(Clone, Debug, Default)]
pub struct Generation {
    pub generators: Generators,
    /// The folder the generated files' paths are under:
    /// `<output>/<assembly>/<generator>/<hint>`. Nothing is written there.
    pub output: PathBuf,
    /// Assemblies the build left generated code for, by index: nothing is
    /// generated for them (see the module documentation).
    pub skip: HashSet<u16>,
}

impl Generation {
    /// No generators at all.
    #[must_use]
    pub fn none() -> Self {
        Self::default()
    }

    /// Runs the generators over `files` and gives each file written a path:
    /// `(path, text, assembly)`, in the order the generators run and each
    /// wrote them.
    pub(crate) fn run(
        &self,
        project: &Project,
        files: Vec<InputFile<'_>>,
    ) -> Vec<(PathBuf, String, u16)> {
        if self.generators.is_empty() {
            return Vec::new();
        }
        let input = GeneratorInput::new(files, project);
        let mut taken: HashMap<PathBuf, usize> = HashMap::new();
        let mut out = Vec::new();
        let mut complete: HashSet<u16> = HashSet::new();
        // None sees what another writes, so they run side by side.
        let timing = rustlyn_semantics::timing::phase("source generators");
        let results: Vec<_> = std::thread::scope(|scope| {
            let input = &input;
            let running: Vec<_> = self
                .generators
                .iter()
                .map(|generator| {
                    std::thread::Builder::new()
                        .stack_size(64 << 20)
                        .spawn_scoped(scope, move || {
                            (generator.generate(input), generator.complete_for(input))
                        })
                        .expect("a thread for a generator")
                })
                .collect();
            running
                .into_iter()
                .map(|generator| {
                    generator
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                })
                .collect()
        });
        drop(timing);
        for (generator, (written, covered)) in self.generators.iter().zip(results) {
            for source in written {
                if self.skip.contains(&source.assembly) || complete.contains(&source.assembly) {
                    continue;
                }
                let assembly = input
                    .assembly_name(source.assembly)
                    .unwrap_or("_")
                    .to_string();
                let base = self
                    .output
                    .join(assembly)
                    .join(generator.name())
                    .join(&source.hint);
                // The same name twice is two files.
                let seen = taken.entry(base.clone()).or_insert(0);
                *seen += 1;
                let path = if *seen == 1 {
                    base
                } else {
                    base.with_file_name(format!("{}~{}", source.hint, seen))
                };
                out.push((path, source.text, source.assembly));
            }
            complete.extend(covered);
        }
        out
    }
}

/// Whether `path` is one of the generated files of `output`.
#[must_use]
pub fn is_generated_path(output: &Path, path: &Path) -> bool {
    !output.as_os_str().is_empty() && path.starts_with(output)
}

/// The folder a session's generated files are said to be under, for a
/// project in `root`.
#[must_use]
pub fn output_folder(root: &Path) -> PathBuf {
    root.join("obj").join("rustlyn-generated")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::ProjectKind;
    use crate::semantic::Semantic;

    /// What a folder holds for an assembly is compiled into it, and the
    /// generators after the folder write nothing more for that assembly.
    #[test]
    fn a_folder_of_generated_code_is_compiled_and_comes_first() {
        let folder = std::env::temp_dir().join(format!(
            "rustlyn-generators-folder-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&folder);
        let file = folder.join("Game/SomeGenerator/Some.Generator/S.g.cs");
        std::fs::create_dir_all(file.parent().expect("a parent")).expect("a folder");
        std::fs::write(&file, "partial class S { int _hp; }").expect("writing");
        let project = Project {
            kind: ProjectKind::Msbuild,
            projects: 1,
            roots: Vec::new(),
            intermediates: Vec::new(),
            files: Vec::new(),
            everything: true,
            references: Vec::new(),
            symbols: Vec::new(),
            generated: String::new(),
            assemblies: vec!["Game".into()],
            owned_files: Vec::new(),
            owned_folders: vec![(PathBuf::from("/p"), 0)],
            language_versions: Vec::new(),
            owned_only: false,
            unbuilt: Vec::new(),
            assembly_symbols: Vec::new(),
            assembly_references: Vec::new(),
            shared_files: Vec::new(),
            assembly_metadata: Vec::new(),
            assembly_warnings: Vec::new(),
            assembly_nullable: Vec::new(),
        };
        let user = "[Scellecs.Morpeh.IncludeStash(typeof(Hp))] partial class S { int M() => _hp; }";
        let generation = Generation {
            generators: Generators::none()
                .with(Folder::new(&folder))
                .with(morpeh::Morpeh::default()),
            output: PathBuf::from("/p/obj/rustlyn-generated"),
            skip: HashSet::new(),
        };
        let semantic = Semantic::build_with(
            project,
            vec![(PathBuf::from("/p/S.cs"), user.to_string())],
            &[],
            None,
            &generation,
        );
        let _ = std::fs::remove_dir_all(&folder);
        assert_eq!(
            semantic.generated_files(),
            [Path::new(
                "/p/obj/rustlyn-generated/Game/Folder/SomeGenerator/Some.Generator/S.g.cs"
            )]
        );
        let found: Vec<String> = crate::deep(|| {
            semantic
                .diagnostics(Path::new("/p/S.cs"), None)
                .unwrap_or_default()
                .into_iter()
                .filter(|diagnostic| diagnostic.code().to_string() == "CS0103")
                .map(|diagnostic| diagnostic.message().to_string())
                .collect()
        });
        assert_eq!(found, Vec::<String>::new());
    }
}
