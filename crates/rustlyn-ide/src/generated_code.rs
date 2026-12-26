//! The source generators' output kept on disk: where it is, which assemblies
//! have generators, and whether what is there is still what they would write.
//!
//! Unity and the .NET SDK run source generators inside the compiler and leave
//! nothing behind. A host that runs them itself — the language server does,
//! in a process of its own — keeps each assembly's output in a folder of its
//! name under [`folder`], with a [`STAMP_FILE`] beside it: a hash of
//! everything the generators were given. The folder outlives the host, so a
//! compilation made without one has to ask whether the code there is of the
//! sources as they are, and [`refused`] says which is not.
//!
//! Of one assembly the code of one place is read, never of two:
//!
//! 1. the folder here, with a stamp that matches;
//! 2. Unity's `Temp/GeneratedCode`, where earlier versions of the server
//!    wrote, with a stamp that matches;
//! 3. `Temp/GeneratedCode` without a stamp, which Unity wrote, or with that
//!    of an editor that runs the generators itself.
//!
//! Where none does, the assembly has no generated code on disk, and the
//! session's own generators run for it (see [`crate::generators`]). A host
//! that keeps the code fresh by itself skips the question
//! ([`crate::Session::trust_generated_code`]): between a save and the end of
//! the generators' run no stamp matches, and the code of a moment ago is far
//! better than none.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use crate::formats::json::Json;
use crate::msbuild::{built_assembly, intermediate_folder, intermediate_folders};
use crate::project::{
    ProjectFile, UnityScan, in_ignored_folder, parallel_io, project_files, read_dir_kinds,
    unity_root,
};

/// Beside the code of each assembly: what [`stamp`] said when it was written.
pub const STAMP_FILE: &str = ".rustlyn-stamp";

/// Beside code in Unity's `Temp/GeneratedCode` that the Pilot editor keeps: it
/// runs the generators itself after a save, and a [`STAMP_FILE`] there is of
/// a server that wrote before it.
const EDITOR_STAMP_FILE: &str = ".pilot-stamp";

/// Raised when the same inputs are to be generated for again.
const STAMP_VERSION: &str = "rustlyn-generated-2";

/// The folder in the project at `root` for all that Rustlyn keeps about it,
/// which neither git nor a build looks into and which goes when the project
/// does: in Unity's `Library`, or in the `obj` of the folder. The dot keeps
/// the .NET SDK from compiling what is there where a project beside it has
/// its own `obj` elsewhere, and this one is a folder like any other.
#[must_use]
pub fn home(root: &Path) -> PathBuf {
    match unity_root(root) {
        Some(unity) => unity.join("Library").join("Rustlyn"),
        None => root.join("obj").join(".rustlyn"),
    }
}

/// Whether the project at `root` is Unity's, or the folder holds one that is.
#[must_use]
pub fn is_unity(root: &Path) -> bool {
    unity_root(root).is_some()
}

/// Where the generated code of the project at `root` is kept, a folder for
/// each assembly.
#[must_use]
pub fn folder(root: &Path) -> PathBuf {
    home(root).join(if is_unity(root) {
        "Generated"
    } else {
        "generated"
    })
}

/// Makes [`home`], and keeps git out of it whatever the repository ignores.
///
/// # Errors
///
/// Fails when the project's folder cannot be written to.
pub fn make_home(root: &Path) -> std::io::Result<PathBuf> {
    let home = home(root);
    std::fs::create_dir_all(&home)?;
    std::fs::write(home.join(".gitignore"), "*\n")?;
    Ok(home)
}

/// Every folder that holds an assembly's generated code in a folder of the
/// assembly's name, those of files no one wrote to disk included.
#[must_use]
pub fn places(root: &Path) -> Vec<PathBuf> {
    let mut places = vec![folder(root)];
    places.extend(unity_root(root).map(|unity| unity.join("Temp").join("GeneratedCode")));
    places.push(crate::generators::output_folder(root));
    places
}

/// What the compiler is given for an assembly that has generators.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AssemblyInputs {
    pub name: String,
    /// The project file or Unity's response file that says so.
    pub described_by: PathBuf,
    pub lang_version: Option<String>,
    pub nullable: Option<String>,
    pub defines: Vec<String>,
    /// The files of the last build and those that are the assembly's now.
    pub sources: Vec<PathBuf>,
    pub references: Vec<PathBuf>,
    /// The generators' assemblies, and those of other analyzers.
    pub analyzers: Vec<PathBuf>,
    pub additional_files: Vec<PathBuf>,
    pub analyzer_config_files: Vec<PathBuf>,
    /// Which to generate for first: 0 for `Assembly-CSharp*`, 1 for what is
    /// in the project, 2 for a Unity package.
    pub priority: u8,
    /// Generators the assembly should have and cannot: a project of the
    /// solution that was not built.
    pub unbuilt: Vec<PathBuf>,
}

impl AssemblyInputs {
    /// Every file the generators are given or are, by what each is to them.
    fn files(&self) -> [&Vec<PathBuf>; 5] {
        [
            &self.analyzers,
            &self.sources,
            &self.additional_files,
            &self.analyzer_config_files,
            &self.references,
        ]
    }
}

/// Every assembly of the project at `root` that has generators, the most
/// wanted first.
#[must_use]
pub fn assemblies(root: &Path) -> Vec<AssemblyInputs> {
    assemblies_of(root, None, &|_| true)
}

/// Those of [`assemblies`] whose names, as [`key`] spells them, are wanted.
fn assemblies_of(
    root: &Path,
    scan: Option<&UnityScan>,
    wanted: &(dyn Fn(&str) -> bool + Sync),
) -> Vec<AssemblyInputs> {
    let mut found = match unity_root(root) {
        Some(unity) => unity_assemblies(&unity, scan, wanted),
        None => sdk_assemblies(root),
    };
    found.retain(|assembly| wanted(&key(Path::new(&assembly.name))));
    found.sort_by(|a, b| {
        a.priority
            .cmp(&b.priority)
            .then_with(|| a.name.cmp(&b.name))
    });
    found
}

/// A hash of everything an assembly's generators are given: of each file its
/// length and time, not its text.
///
/// Paths are taken relative to `root`, so that it does not matter how who
/// asks spells the folder. A file that is not there is as one that was never
/// listed: Unity's list is of its last build, and may name some deleted since.
#[must_use]
pub fn stamp(root: &Path, assembly: &AssemblyInputs) -> String {
    stamps(root, &[assembly]).remove(0)
}

/// [`stamp`] of each of `assemblies`: a library they all reference is looked
/// at once.
#[must_use]
pub fn stamps(root: &Path, assemblies: &[&AssemblyInputs]) -> Vec<String> {
    let mut known: HashMap<&Path, Option<String>> = assemblies
        .iter()
        .flat_map(|assembly| assembly.files())
        .flatten()
        .map(|path| (path.as_path(), None))
        .collect();
    let paths: Vec<PathBuf> = known.keys().map(|path| path.to_path_buf()).collect();
    let root = key(root);
    let found = crate::session::batch_stamps(&paths);
    let entries = parallel_io(paths.len(), |index| {
        let (length, modified) = found[index]?;
        let path = key(&paths[index]);
        let path = path.strip_prefix(&root).unwrap_or(&path);
        Some(format!("{path}={length}:{modified}|"))
    });
    for (path, entry) in paths.iter().zip(entries) {
        if let Some(known) = known.get_mut(path.as_path()) {
            *known = entry;
        }
    }
    parallel_io(assemblies.len(), |index| {
        let assembly = assemblies[index];
        let mut text = format!(
            "{STAMP_VERSION}\n{}\n{}\n{}\n",
            assembly.name,
            assembly.lang_version.as_deref().unwrap_or_default(),
            assembly.nullable.as_deref().unwrap_or_default(),
        );
        let mut defines: Vec<&String> = assembly.defines.iter().collect();
        defines.sort();
        defines.dedup();
        for define in defines {
            text.push_str(define);
            text.push(';');
        }
        for list in assembly.files() {
            text.push('\n');
            let mut files: Vec<&str> = list
                .iter()
                .filter_map(|path| known.get(path.as_path())?.as_deref())
                .collect();
            files.sort_unstable();
            files.dedup();
            text.extend(files);
        }
        let first = crate::fingerprint::hash(text.as_bytes());
        text.push('#');
        let second = crate::fingerprint::hash(text.as_bytes());
        format!("{first:016x}{second:016x}")
    })
}

/// The stamp beside the code in `folder`, the folder of one assembly.
#[must_use]
pub fn written_stamp(folder: &Path) -> Option<String> {
    std::fs::read_to_string(folder.join(STAMP_FILE))
        .ok()
        .map(|stamp| stamp.trim().to_string())
}

/// What a compilation makes of the generated code on disk.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum OnDisk {
    /// It reads what is of the sources as they are: see the [module](self).
    #[default]
    Checked,
    /// It reads what is there, whatever the stamps say
    /// ([`crate::Session::trust_generated_code`]).
    Trusted,
    /// It reads none ([`crate::Session::ignore_generated_code`]).
    Ignored,
}

/// The folders of assemblies that are not to be read, of those under
/// [`folder`] and under Unity's `Temp/GeneratedCode`. See the
/// [module](self) for the rule, and for what `trusted` leaves out of it.
/// `scan` is of the project's scripts, where one was made.
pub(crate) fn refused(root: &Path, scan: Option<&UnityScan>, trusted: bool) -> HashSet<PathBuf> {
    let folders = |directory: &Path| -> Vec<PathBuf> {
        read_dir_kinds(directory)
            .into_iter()
            .filter(|(_, is_dir)| *is_dir)
            .map(|(path, _)| path)
            .collect()
    };
    let ours = folders(&folder(root));
    let units =
        unity_root(root).map_or_else(Vec::new, |unity| folders(&unity.join("Temp/GeneratedCode")));
    let name = |folder: &Path| key(Path::new(folder.file_name().unwrap_or_default()));
    if trusted {
        let ours: HashSet<String> = ours.iter().map(|folder| name(folder)).collect();
        return units
            .into_iter()
            .filter(|folder| ours.contains(&name(folder)))
            .collect();
    }

    let checking = rustlyn_semantics::timing::phase("check generated code");
    let written: HashMap<&PathBuf, String> = ours
        .iter()
        .chain(
            units
                .iter()
                .filter(|folder| !folder.join(EDITOR_STAMP_FILE).is_file()),
        )
        .filter_map(|folder| Some((folder, written_stamp(folder)?)))
        .collect();
    let stamped: HashSet<String> = written.keys().map(|folder| name(folder)).collect();
    let expected: HashMap<String, String> = if stamped.is_empty() {
        HashMap::new()
    } else {
        let all = assemblies_of(root, scan, &|name| stamped.contains(name));
        let asked: Vec<&AssemblyInputs> = all.iter().collect();
        let names = asked.iter().map(|assembly| key(Path::new(&assembly.name)));
        names.zip(stamps(root, &asked)).collect()
    };
    drop(checking);
    let is_fresh = |folder: &PathBuf| {
        written
            .get(folder)
            .is_some_and(|stamp| expected.get(&name(folder)) == Some(stamp))
    };
    let taken: HashSet<String> = ours
        .iter()
        .filter(|folder| is_fresh(folder))
        .map(|folder| name(folder))
        .collect();
    let old_ours = ours.iter().filter(|folder| !is_fresh(folder));
    let old_units = units.iter().filter(|folder| {
        taken.contains(&name(folder)) || (written.contains_key(folder) && !is_fresh(folder))
    });
    old_ours.chain(old_units).cloned().collect()
}

/// A path as it is compared: one spelling for each file.
fn key(path: &Path) -> String {
    let path = crate::project::normalized(path);
    let path = path.to_string_lossy();
    if cfg!(windows) {
        let path = path.strip_prefix(r"\\?\").unwrap_or(&path);
        path.to_lowercase()
    } else {
        path.into_owned()
    }
}

/// `path` as a build file spells it, relative to `base`.
fn resolved(base: &Path, path: &str) -> PathBuf {
    crate::project::normalized(&base.join(crate::project::native_path(path)))
}

fn has_extension(path: &Path, wanted: &str) -> bool {
    path.extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case(wanted))
}

// MARK: - Unity

/// The assemblies of Unity's last build that had generators, each with the
/// scripts that build was given and those that are the assembly's now: a
/// script written since is in no list of Unity's yet, and is as much a
/// reason to generate again as one that changed.
fn unity_assemblies(
    unity: &Path,
    scan: Option<&UnityScan>,
    wanted: &(dyn Fn(&str) -> bool + Sync),
) -> Vec<AssemblyInputs> {
    let Some(build) = newest_build(&unity.join("Library/Bee/artifacts")) else {
        return Vec::new();
    };
    let responses: Vec<PathBuf> = read_dir_kinds(&build)
        .into_iter()
        // Unity names the file by the assembly.
        .filter(|(path, is_dir)| {
            let name = path.file_stem().map(|name| key(Path::new(name)));
            !is_dir && has_extension(path, "rsp") && name.is_some_and(|name| wanted(&name))
        })
        .map(|(path, _)| path)
        .collect();
    let mut found: Vec<AssemblyInputs> =
        parallel_io(responses.len(), |index| response(unity, &responses[index]))
            .into_iter()
            .flatten()
            .collect();
    if found.is_empty() {
        return found;
    }

    let own;
    let scan = match scan {
        Some(scan) => scan,
        None => {
            own = UnityScan::run(unity, false, true);
            &own
        }
    };
    let mut names: Vec<String> = found.iter().map(|assembly| assembly.name.clone()).collect();
    for name in scan.assembly_names() {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    let owned: HashMap<PathBuf, u16> = scan.ownership(unity, &names).into_iter().collect();
    let mut known: HashSet<String> = found
        .iter()
        .flat_map(|assembly| &assembly.sources)
        .map(|path| key(path))
        .collect();
    for script in &scan.scripts {
        let owner = script
            .ancestors()
            .skip(1)
            .find_map(|folder| owned.get(folder))
            .and_then(|index| found.get_mut(usize::from(*index)));
        if let Some(owner) = owner
            && !in_ignored_folder(script)
            && known.insert(key(script))
        {
            owner.sources.push(script.clone());
        }
    }
    found
}

/// The build Unity made last: the folder with the newest response file of
/// `Assembly-CSharp`, or the newest folder where none has one.
fn newest_build(artifacts: &Path) -> Option<PathBuf> {
    let modified = |path: &Path| {
        std::fs::metadata(path)
            .and_then(|data| data.modified())
            .ok()
    };
    read_dir_kinds(artifacts)
        .into_iter()
        .filter(|(path, is_dir)| *is_dir && has_extension(path, "dag"))
        .map(|(path, _)| {
            let scripts = modified(&path.join("Assembly-CSharp.rsp"));
            let own = modified(&path);
            (scripts.is_some(), scripts.or(own), path)
        })
        .max()
        .map(|(_, _, path)| path)
}

/// What a response file of Unity's compile says, or `None` where it is not
/// one of an assembly with generators.
fn response(unity: &Path, path: &Path) -> Option<AssemblyInputs> {
    let text = std::fs::read_to_string(path).ok()?;
    let mut out = None;
    let mut found = AssemblyInputs {
        described_by: path.to_path_buf(),
        ..AssemblyInputs::default()
    };
    let written = [unity.join("Temp/GeneratedCode"), folder(unity)];
    for line in text.lines() {
        let line = line.trim().trim_start_matches('\u{FEFF}');
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some(option) = line.strip_prefix(['-', '/']) else {
            let script = resolved(unity, unquoted(line));
            if has_extension(&script, "cs")
                && !written.iter().any(|folder| script.starts_with(folder))
            {
                found.sources.push(script);
            }
            continue;
        };
        let Some((name, value)) = option.split_once(':') else {
            continue;
        };
        let file = || resolved(unity, unquoted(value));
        match name.to_ascii_lowercase().as_str() {
            "out" => out = Some(unquoted(value).to_string()),
            "analyzer" | "a" => {
                if has_extension(Path::new(unquoted(value)), "dll") {
                    found.analyzers.push(file());
                }
            }
            "reference" | "r" => {
                found.references.push(resolved(unity, without_alias(value)));
            }
            "define" | "d" => found.defines.extend(
                unquoted(value)
                    .split([';', ','])
                    .map(str::trim)
                    .filter(|define| !define.is_empty())
                    .map(str::to_string),
            ),
            "langversion" => found.lang_version = Some(unquoted(value).to_string()),
            "nullable" => found.nullable = Some(unquoted(value).to_string()),
            "additionalfile" => found.additional_files.push(file()),
            "analyzerconfig" => found.analyzer_config_files.push(file()),
            _ => {}
        }
    }
    let out = PathBuf::from(out?);
    if !has_extension(&out, "dll") || found.analyzers.is_empty() || found.sources.is_empty() {
        return None;
    }
    found.name = out.file_stem()?.to_string_lossy().into_owned();
    let assets = unity.join("Assets");
    let lowered = found.name.to_ascii_lowercase();
    found.priority = if lowered == "assembly-csharp" || lowered.starts_with("assembly-csharp-") {
        0
    } else if found.sources.iter().any(|path| path.starts_with(&assets)) {
        1
    } else {
        2
    };
    Some(found)
}

fn unquoted(text: &str) -> &str {
    let text = text.trim();
    text.strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .unwrap_or(text)
}

/// `Alias="path"`, without the alias.
fn without_alias(reference: &str) -> &str {
    match reference.split_once('=') {
        Some((alias, path)) if !alias.contains(['"', '/', '\\', ':']) => unquoted(path),
        _ => unquoted(reference),
    }
}

// MARK: - the .NET SDK

/// The projects under `root` that have generators: named by an `<Analyzer>`,
/// brought by a package, or built by another project of the solution.
fn sdk_assemblies(root: &Path) -> Vec<AssemblyInputs> {
    let projects = project_files(root);
    // Of all at once, and each then finds its answer.
    let _ = intermediate_folders(&projects.iter().map(PathBuf::as_path).collect::<Vec<_>>());
    parallel_io(projects.len(), |index| sdk_assembly(root, &projects[index]))
        .into_iter()
        .flatten()
        .collect()
}

fn sdk_assembly(root: &Path, path: &Path) -> Option<AssemblyInputs> {
    let project = ProjectFile::read(path)?;
    project.sdk.as_ref()?;
    let mut found = AssemblyInputs {
        name: project.assembly_name.clone(),
        described_by: path.to_path_buf(),
        lang_version: project.language_version.clone(),
        nullable: project.nullable.then(|| "enable".to_string()),
        defines: project.symbols(),
        references: project.hint_paths.clone(),
        priority: 1,
        ..AssemblyInputs::default()
    };
    let existing = |paths: &[PathBuf]| -> Vec<PathBuf> {
        paths
            .iter()
            .filter(|path| path.is_file())
            .cloned()
            .collect()
    };
    found.analyzers = existing(&project.analyzers);
    found.additional_files = existing(&project.additional_files);
    for generator in &project.generator_projects {
        let built = ProjectFile::read(generator)
            .and_then(|project| built_assembly(generator, &project.assembly_name));
        match built {
            Some(built) => found.analyzers.push(built),
            None => found.unbuilt.push(generator.clone()),
        }
    }
    let intermediate = intermediate_folder(path);
    if let Ok(text) = std::fs::read_to_string(intermediate.join("project.assets.json"))
        && let Some(assets) = Json::parse(text.as_bytes())
    {
        found.analyzers.extend(package_analyzers(&assets));
        found
            .references
            .extend(crate::project::package_references(&assets));
    }
    if found.analyzers.is_empty() && found.unbuilt.is_empty() {
        return None;
    }
    found
        .references
        .extend(crate::project::framework_references(
            project.frameworks.first().map(String::as_str),
        ));
    for folder in [&project.directory, &root.to_path_buf()] {
        let config = folder.join(".editorconfig");
        if config.is_file() {
            found.analyzer_config_files.push(config);
        }
    }
    files_with(
        &intermediate,
        "globalconfig",
        0,
        &mut |_| false,
        &mut found.analyzer_config_files,
    );
    files_with(
        &project.directory,
        "cs",
        0,
        &mut |folder| {
            folder == intermediate
                || folder.file_name().is_some_and(|name| {
                    let name = name.to_string_lossy();
                    name.starts_with('.') || name == "bin" || name == "obj"
                })
        },
        &mut found.sources,
    );
    for list in [
        &mut found.analyzers,
        &mut found.references,
        &mut found.additional_files,
        &mut found.analyzer_config_files,
        &mut found.sources,
    ] {
        let mut seen = HashSet::new();
        list.retain(|path| seen.insert(key(path)));
    }
    (!found.sources.is_empty()).then_some(found)
}

fn files_with(
    directory: &Path,
    extension: &str,
    depth: usize,
    skipped: &mut dyn FnMut(&Path) -> bool,
    found: &mut Vec<PathBuf>,
) {
    if depth > 32 {
        return;
    }
    for (path, is_dir) in read_dir_kinds(directory) {
        if is_dir {
            if !skipped(&path) {
                files_with(&path, extension, depth + 1, skipped, found);
            }
        } else if has_extension(&path, extension) {
            found.push(path);
        }
    }
}

/// The C# analyzers of the packages a restore resolved.
fn package_analyzers(assets: &Json) -> Vec<PathBuf> {
    let folders: Vec<&str> = assets
        .get("packageFolders")
        .and_then(Json::as_object)
        .unwrap_or_default()
        .iter()
        .map(|(path, _)| path.as_str())
        .collect();
    let mut found = Vec::new();
    for (_, library) in assets
        .get("libraries")
        .and_then(Json::as_object)
        .unwrap_or_default()
    {
        let Some(relative) = library.get("path").and_then(Json::as_str) else {
            continue;
        };
        for file in library
            .get("files")
            .and_then(Json::as_array)
            .unwrap_or_default()
            .iter()
            .filter_map(Json::as_str)
        {
            let lowered = file.to_ascii_lowercase();
            let is_csharp = lowered.ends_with(".dll")
                && lowered.starts_with("analyzers/dotnet/")
                && !lowered.contains("/vb/");
            if is_csharp
                && let Some(path) = folders
                    .iter()
                    .map(|folder| resolved(&Path::new(folder).join(relative), file))
                    .find(|path| path.is_file())
            {
                found.push(path);
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Session;
    use crate::project::Project;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> Self {
            let path = std::env::temp_dir().join(format!(
                "rustlyn-generated-{name}-{}-{:?}",
                std::process::id(),
                std::thread::current().id()
            ));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).expect("a folder");
            Self(path)
        }

        fn write(&self, name: &str, text: &str) -> PathBuf {
            let path = self.0.join(name);
            std::fs::create_dir_all(path.parent().expect("a parent")).expect("a folder");
            std::fs::write(&path, text).expect("written");
            path
        }

        /// The generated files a compilation of the project reads, by where
        /// they are in it.
        fn read(&self, trusted: bool) -> Vec<String> {
            let (project, places) = Project::discover_in(
                &self.0,
                &[],
                None,
                if trusted {
                    OnDisk::Trusted
                } else {
                    OnDisk::Checked
                },
            );
            let mut found: Vec<String> = project
                .files
                .iter()
                .filter(|path| crate::project::is_generated(&places, path))
                .filter_map(|path| path.strip_prefix(&self.0).ok())
                .map(|path| path.to_string_lossy().replace('\\', "/"))
                .collect();
            found.sort();
            found
        }

        /// Writes what the host would have for `Game` and stamps it.
        fn generate(&self, place: &str) {
            self.write(&format!("{place}/Game/Gen/Player.g.cs"), "class G { }\n");
            let assembly = assemblies(&self.0)
                .into_iter()
                .find(|assembly| assembly.name == "Game")
                .expect("an assembly with a generator");
            let stamp = stamp(&self.0, &assembly);
            self.write(&format!("{place}/Game/{STAMP_FILE}"), &stamp);
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    const OURS: &str = "Library/Rustlyn/Generated";
    const UNITYS: &str = "Temp/GeneratedCode";

    /// Unity's project of an assembly `Game` with a generator, compiled once.
    fn unity(name: &str) -> TempDir {
        let dir = TempDir::new(name);
        dir.write(
            "ProjectSettings/ProjectVersion.txt",
            "m_EditorVersion: 6000.0.0f1\n",
        );
        dir.write("Assets/Game/Game.asmdef", "{ \"name\": \"Game\" }");
        dir.write("Assets/Game/Player.cs", "class Player { }\n");
        dir.write("Assets/Game/Enemy.cs", "class Enemy { }\n");
        dir.write("Assets/Gen.dll", "not really one");
        dir.write(
            "Library/Bee/artifacts/1900b0aE.dag/Game.rsp",
            "-target:library\n-out:\"Library/Bee/artifacts/1900b0aE.dag/Game.dll\"\n\
             -define:UNITY_EDITOR\n-analyzer:\"Assets/Gen.dll\"\n\
             \"Assets/Game/Player.cs\"\n\"Assets/Game/Enemy.cs\"\n",
        );
        dir
    }

    fn at(place: &str) -> Vec<String> {
        vec![format!("{place}/Game/Gen/Player.g.cs")]
    }

    #[test]
    fn code_is_read_while_its_stamp_matches() {
        let dir = unity("fresh");
        dir.generate(OURS);
        assert_eq!(dir.read(false), at(OURS));

        // The compilation has it as the assembly's own, and to be read only.
        let session = Session::new(&dir.0, None, Vec::new());
        session.compile(&[dir.0.join("Assets/Game/Player.cs")]);
        let semantic = session.semantic().expect("compiled");
        let generated = dir.0.join(&at(OURS)[0]);
        assert_eq!(semantic.text(&generated), Some("class G { }\n"));
        assert!(session.is_generated(&generated));
    }

    #[test]
    fn code_of_sources_that_changed_is_not_read() {
        type Change = fn(&TempDir);
        let changes: [(&str, Change); 5] = [
            ("changed", |dir| {
                dir.write("Assets/Game/Player.cs", "class Player { int added; }\n");
            }),
            ("added", |dir| {
                dir.write("Assets/Game/New/Added.cs", "class Added { }\n");
            }),
            ("deleted", |dir| {
                std::fs::remove_file(dir.0.join("Assets/Game/Enemy.cs")).expect("removed");
            }),
            ("generator", |dir| {
                dir.write("Assets/Gen.dll", "another version of it");
            }),
            ("removed", |dir| {
                std::fs::remove_dir_all(dir.0.join("Library/Bee")).expect("removed");
            }),
        ];
        for (name, change) in changes {
            let dir = unity(name);
            dir.generate(OURS);
            change(&dir);
            assert_eq!(dir.read(false), Vec::<String>::new(), "{name}");
            // A host that generates again meanwhile keeps what there is.
            assert_eq!(dir.read(true), at(OURS), "{name}");
        }
        // A script of another assembly is none of its business.
        let dir = unity("elsewhere");
        dir.generate(OURS);
        dir.write("Assets/Other.cs", "class Other { }\n");
        assert_eq!(dir.read(false), at(OURS));
    }

    #[test]
    fn code_added_after_unitys_build_is_among_the_sources() {
        let dir = unity("sources");
        dir.write("Assets/Game/New/Added.cs", "class Added { }\n");
        dir.write("Assets/Game/Samples~/Ignored.cs", "class Ignored { }\n");
        let [game] = &assemblies(&dir.0)[..] else {
            panic!("one assembly has a generator");
        };
        let names: Vec<_> = game
            .sources
            .iter()
            .filter_map(|path| path.file_name())
            .collect();
        assert_eq!(names, ["Player.cs", "Enemy.cs", "Added.cs"]);
        // Generated for with that list, it is fresh.
        dir.generate(OURS);
        assert_eq!(dir.read(false), at(OURS));
    }

    #[test]
    fn one_place_is_read_for_an_assembly() {
        // Unity's own has no stamp, and is read as it is.
        let dir = unity("unitys");
        dir.write(&at(UNITYS)[0], "class G { }\n");
        assert_eq!(dir.read(false), at(UNITYS));
        assert_eq!(dir.read(true), at(UNITYS));

        // Ours comes first while it is fresh, and gives way when it is not.
        dir.generate(OURS);
        assert_eq!(dir.read(false), at(OURS));
        assert_eq!(dir.read(true), at(OURS));
        dir.write("Assets/Game/Player.cs", "class Player { int added; }\n");
        assert_eq!(dir.read(false), at(UNITYS));

        // What a server left in `Temp` is asked the same question.
        let dir = unity("temp");
        dir.generate(UNITYS);
        assert_eq!(dir.read(false), at(UNITYS));
        dir.write("Assets/Game/Player.cs", "class Player { int added; }\n");
        assert_eq!(dir.read(false), Vec::<String>::new());
    }

    #[test]
    fn code_an_editor_keeps_is_read_whatever_a_server_left_beside_it() {
        // A server wrote to `Temp`, then the editor did and does after each
        // save: the server's stamp says nothing about what is there now.
        let dir = unity("editors");
        dir.generate(UNITYS);
        dir.write("Assets/Game/Player.cs", "class Player { int added; }\n");
        dir.write(&format!("{UNITYS}/Game/{EDITOR_STAMP_FILE}"), "its own");
        assert_eq!(dir.read(false), at(UNITYS));
        assert_eq!(dir.read(true), at(UNITYS));

        // Ours gives way to it like to Unity's.
        dir.generate(OURS);
        assert_eq!(dir.read(false), at(OURS));
        dir.write("Assets/Game/Enemy.cs", "class Enemy { int added; }\n");
        assert_eq!(dir.read(false), at(UNITYS));
    }

    #[test]
    fn code_without_a_stamp_is_unfinished() {
        let dir = unity("unfinished");
        dir.generate(OURS);
        std::fs::remove_file(dir.0.join(OURS).join("Game").join(STAMP_FILE)).expect("removed");
        assert_eq!(dir.read(false), Vec::<String>::new());
        assert_eq!(dir.read(true), at(OURS));
    }

    #[test]
    fn generators_of_the_session_run_where_no_code_is_read() {
        struct Marks;
        impl crate::generators::SourceGenerator for Marks {
            fn name(&self) -> &str {
                "Marks"
            }
            fn generate(
                &self,
                input: &crate::generators::GeneratorInput<'_>,
            ) -> Vec<crate::generators::GeneratedSource> {
                let assembly = input
                    .files()
                    .iter()
                    .find(|file| file.path.ends_with("Player.cs"))
                    .map_or(u16::MAX, |file| file.assembly);
                vec![crate::generators::GeneratedSource {
                    assembly,
                    hint: "Mark.g.cs".into(),
                    text: "class Mark { }".into(),
                }]
            }
        }
        let dir = unity("session");
        dir.generate(OURS);
        let session = Session::new(&dir.0, None, Vec::new());
        session.set_generators(crate::generators::Generators::none().with(Marks));
        let scripts = ["Player", "Enemy"].map(|name| dir.0.join(format!("Assets/Game/{name}.cs")));
        let count = |session: &Session| {
            session.compile(&scripts);
            let semantic = session.semantic().expect("compiled");
            semantic.generated_files().len()
        };
        assert_eq!(count(&session), 0, "the code on disk is all there is");
        dir.write("Assets/Game/Player.cs", "class Player { int added; }\n");
        assert_eq!(count(&session), 1);
        dir.generate(OURS);
        assert_eq!(count(&session), 0);
    }

    #[test]
    fn a_stamp_does_not_depend_on_how_the_folder_is_spelled() {
        let dir = unity("spelling");
        let of = |root: &Path| stamp(root, &assemblies(root)[0]);
        let expected = of(&dir.0);
        assert_eq!(of(&dir.0.join("")), expected);
        assert_eq!(of(&dir.0.join("Assets").join("..").join(".")), expected);
        if cfg!(windows) {
            let slashes = dir.0.to_string_lossy().replace('\\', "/");
            assert_eq!(of(Path::new(&slashes)), expected);
            assert_eq!(of(Path::new(&slashes.to_uppercase())), expected);
        }
    }

    const APP: &str = "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup>\
        <TargetFramework>net8.0</TargetFramework></PropertyGroup><ItemGroup>\
        <ProjectReference Include=\"..\\Gen\\Gen.csproj\" OutputItemType=\"Analyzer\" \
        ReferenceOutputAssembly=\"false\" /></ItemGroup></Project>";

    #[test]
    fn a_generator_another_project_builds_is_found_once_it_is_built() {
        let dir = TempDir::new("sdk");
        dir.write("App/Game.csproj", APP);
        dir.write("App/Player.cs", "class Player { }\n");
        dir.write(
            "Gen/Gen.csproj",
            "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup>\
             <TargetFramework>netstandard2.0</TargetFramework>\
             <AssemblyName>My.Generator</AssemblyName></PropertyGroup></Project>",
        );
        dir.write("Gen/Generator.cs", "class Generator { }\n");
        let game = |dir: &TempDir| {
            let mut found = assemblies(&dir.0);
            assert_eq!(found.len(), 1, "{found:?}");
            found.remove(0)
        };
        let project = dir.0.join("Gen").join("Gen.csproj");
        assert_eq!(game(&dir).unbuilt, [project]);
        assert!(game(&dir).analyzers.is_empty());

        dir.write("Gen/bin/Debug/netstandard2.0/My.Generator.dll", "old");
        std::thread::sleep(std::time::Duration::from_millis(20));
        let built = dir.write("Gen/bin/Release/netstandard2.0/My.Generator.dll", "new");
        assert_eq!(game(&dir).analyzers, [built]);
        assert!(game(&dir).unbuilt.is_empty());

        // The code kept for it is in `obj`, under the same rule.
        dir.write("App/Game.csproj", &APP.replace("Analyzer\"", "Analyzer\" "));
        let ours = "obj/.rustlyn/generated";
        dir.write(&format!("{ours}/Game/Gen/Player.g.cs"), "class G { }\n");
        dir.write(
            &format!("{ours}/Game/{STAMP_FILE}"),
            &stamp(&dir.0, &game(&dir)),
        );
        assert_eq!(dir.read(false), at(ours));
        dir.write("App/Added.cs", "class Added { }\n");
        assert_eq!(dir.read(false), Vec::<String>::new());
        assert_eq!(dir.read(true), at(ours));
    }
}
