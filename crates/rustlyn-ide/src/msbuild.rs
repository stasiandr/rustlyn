//! Asking MSBuild where a project keeps what it builds.
//!
//! Project files are read here without it (see [`crate::project`]), and the
//! two folders of a project are where they always are: `obj` and `bin` in
//! it. A repository may move them, in terms only an evaluation of the whole
//! project settles, and then the packages of a project — and the generators
//! they bring — are found only by asking. That starts a process which takes
//! the better part of a second, so it is asked only of a project whose files
//! mention what moves a folder, and once for as long as they stay the same.
//! Of many projects moved by the files they share, one is asked: where it
//! keeps things shows where the others do.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use crate::project::{normalized, parallel_io, stamp_of};

/// How long an evaluation may take: a first one of the day, with a cold
/// disk, takes seconds.
const TIMEOUT: Duration = Duration::from_secs(30);

/// How many evaluations run at once: each is a .NET process of its own.
const AT_ONCE: usize = 4;

/// What a project file says when `obj` is not in its usual place.
const MOVES_OBJ: [&str; 4] = [
    "BaseIntermediateOutputPath",
    "MSBuildProjectExtensionsPath",
    "UseArtifactsOutput",
    "ArtifactsPath",
];

/// The same of `bin`; the first is in the name of the second too.
const MOVES_BIN: [&str; 3] = ["OutputPath", "UseArtifactsOutput", "ArtifactsPath"];

/// The files imported into every project below them.
const SHARED: [&str; 2] = ["Directory.Build.props", "Directory.Build.targets"];

/// What a restore leaves for a build, in the intermediate folder.
const ASSETS: &str = "project.assets.json";

/// One of the projects asked about, and the files that say where its folders
/// are.
type Moved = (usize, Vec<PathBuf>);

/// The folder of each of `projects` with what its restore and build leave
/// for later ones, `project.assets.json` first of all.
pub(crate) fn intermediate_folders(projects: &[&Path]) -> Vec<PathBuf> {
    const PROPERTY: &str = "MSBuildProjectExtensionsPath";
    let mut found: Vec<Option<PathBuf>> = projects
        .iter()
        .map(|project| {
            let usual = project.parent().unwrap_or(Path::new("")).join("obj");
            usual.join(ASSETS).is_file().then_some(usual)
        })
        .collect();
    // Those whose files move the folder, by the shared files that do.
    let mut moved: HashMap<Vec<PathBuf>, Vec<Moved>> = HashMap::new();
    for (index, project) in projects.iter().enumerate() {
        if found[index].is_some() {
            continue;
        }
        let files = files_of(project);
        let says: Vec<PathBuf> = files
            .iter()
            .filter(|path| mentions(path, &MOVES_OBJ))
            .cloned()
            .collect();
        if !says.is_empty() {
            moved.entry(says).or_default().push((index, files));
        }
    }
    let mut asked: Vec<(bool, Vec<Moved>)> = Vec::new();
    for (says, mut members) in moved {
        members.retain(|(index, files)| {
            let known = kept(projects[*index], PROPERTY, files);
            if let Some(answer) = &known {
                found[*index].clone_from(answer);
            }
            known.is_none()
        });
        // What a project says itself is of that project alone.
        let shared = !members
            .iter()
            .any(|(index, _)| says.iter().any(|path| path == projects[*index]));
        if !members.is_empty() {
            asked.push((shared, members));
        }
    }
    let ask = |(index, files): &Moved| property(projects[*index], PROPERTY, files);
    let examples = parallel_at_once(asked.len(), |group| ask(&asked[group].1[0]));
    let mut unlike = Vec::new();
    for ((shared, members), example) in asked.iter().zip(&examples) {
        let first = members[0].0;
        found[first].clone_from(example);
        for member in &members[1..] {
            let (index, files) = member;
            let folder = example.as_deref().filter(|_| *shared).and_then(|example| {
                let folder = alike(example, projects[first], projects[*index])?;
                // Where neither is restored nothing speaks against it.
                let is_there = folder.join(ASSETS).is_file();
                (is_there || !example.join(ASSETS).is_file()).then_some(folder)
            });
            if folder.is_some() {
                keep(projects[*index], PROPERTY, stamps_of(files), folder.clone());
                found[*index] = folder;
            } else {
                unlike.push(member);
            }
        }
    }
    let answers = parallel_at_once(unlike.len(), |index| ask(unlike[index]));
    for ((index, _), folder) in unlike.into_iter().zip(answers) {
        found[*index] = folder;
    }
    projects
        .iter()
        .zip(found)
        .map(|(project, folder)| {
            folder.unwrap_or_else(|| project.parent().unwrap_or(Path::new("")).join("obj"))
        })
        .collect()
}

/// [`intermediate_folders`] of one project.
pub(crate) fn intermediate_folder(project: &Path) -> PathBuf {
    intermediate_folders(&[project]).remove(0)
}

/// The folder of `other` where that of `project` is `folder`: beside the
/// project in the same way, or named by it.
fn alike(folder: &Path, project: &Path, other: &Path) -> Option<PathBuf> {
    if let Ok(inside) = folder.strip_prefix(project.parent()?) {
        return Some(other.parent()?.join(inside));
    }
    let name = project.file_stem()?;
    let mut named = false;
    let path = folder
        .components()
        .map(|component| {
            if component.as_os_str() == name {
                named = true;
                other.file_stem().unwrap_or_default()
            } else {
                component.as_os_str()
            }
        })
        .collect();
    named.then_some(path)
}

/// [`parallel_io`] with a few at a time.
fn parallel_at_once<T: Send>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let lanes = AT_ONCE.min(count);
    let mut results: Vec<(usize, T)> = parallel_io(lanes, |lane| {
        (lane..count)
            .step_by(lanes)
            .map(|index| (index, work(index)))
            .collect::<Vec<_>>()
    })
    .into_iter()
    .flatten()
    .collect();
    results.sort_by_key(|(index, _)| *index);
    results.into_iter().map(|(_, result)| result).collect()
}

/// The assembly `name` that a build of `project` made last, or `None` where
/// it was not built.
pub(crate) fn built_assembly(project: &Path, name: &str) -> Option<PathBuf> {
    let file = format!("{name}.dll");
    let mut found = Vec::new();
    // `bin/<configuration>/<framework>/`.
    let bin = project.parent()?.join("bin");
    for configuration in crate::project::subdirectories(&bin) {
        found.push(configuration.join(&file));
        for framework in crate::project::subdirectories(&configuration) {
            found.push(framework.join(&file));
        }
    }
    let newest = found
        .into_iter()
        .map(|path| (stamp_of(&path).1, path))
        .filter(|(modified, _)| *modified != 0)
        .max();
    match newest {
        Some((_, path)) => Some(path),
        None => {
            let files = files_of(project);
            if !files.iter().any(|path| mentions(path, &MOVES_BIN)) {
                return None;
            }
            kept(project, "TargetPath", &files)
                .unwrap_or_else(|| property(project, "TargetPath", &files))
                .filter(|path| path.is_file())
        }
    }
}

/// The files that say where the folders of `project` are: its own, and those
/// shared by all the projects below them.
fn files_of(project: &Path) -> Vec<PathBuf> {
    std::iter::once(project.to_path_buf())
        .chain(
            project
                .ancestors()
                .skip(1)
                .flat_map(|folder| SHARED.map(|name| folder.join(name))),
        )
        .filter(|path| path.is_file())
        .collect()
}

fn mentions(path: &Path, words: &[&str]) -> bool {
    std::fs::read_to_string(path).is_ok_and(|text| words.iter().any(|word| text.contains(word)))
}

type Stamps = Vec<(u64, u128)>;
type Answers = HashMap<(PathBuf, &'static str), (Stamps, Option<PathBuf>)>;

/// What was answered, and of what files.
static ANSWERS: Mutex<Option<Answers>> = Mutex::new(None);

fn stamps_of(files: &[PathBuf]) -> Stamps {
    files.iter().map(|path| stamp_of(path)).collect()
}

/// What was answered for `project` while `files` were as they are.
fn kept(project: &Path, name: &'static str, files: &[PathBuf]) -> Option<Option<PathBuf>> {
    let answers = ANSWERS.lock().ok()?;
    let (of, answer) = answers.as_ref()?.get(&(project.to_path_buf(), name))?;
    (*of == stamps_of(files)).then(|| answer.clone())
}

fn keep(project: &Path, name: &'static str, stamps: Stamps, answer: Option<PathBuf>) {
    if let Ok(mut answers) = ANSWERS.lock() {
        answers
            .get_or_insert_with(HashMap::new)
            .insert((project.to_path_buf(), name), (stamps, answer));
    }
}

/// The path `name` has in `project`, or `None` where MSBuild is not there or
/// does not say.
fn property(project: &Path, name: &'static str, files: &[PathBuf]) -> Option<PathBuf> {
    let stamps = stamps_of(files);
    let answer = evaluate(project, name);
    keep(project, name, stamps, answer.clone());
    answer
}

fn evaluate(project: &Path, name: &str) -> Option<PathBuf> {
    let folder = project.parent()?;
    let mut command = Command::new("dotnet");
    command
        .arg("msbuild")
        .arg(project)
        .args(["-nologo", &format!("-getProperty:{name}")])
        // An SDK is chosen by the `global.json` above the project.
        .current_dir(folder)
        // Never this process's own: a language server talks over them.
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt as _;
        const CREATE_NO_WINDOW: u32 = 0x0800_0000;
        command.creation_flags(CREATE_NO_WINDOW);
    }
    let mut child = command.spawn().ok()?;
    let started = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) if status.success() => break,
            Ok(None) if started.elapsed() < TIMEOUT => {
                std::thread::sleep(Duration::from_millis(10));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
    let output = child.wait_with_output().ok()?;
    let text = String::from_utf8(output.stdout).ok()?;
    let path = text.trim();
    (!path.is_empty() && !path.contains('\n'))
        .then(|| normalized(&folder.join(crate::project::native_path(path))))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_folder_shows_where_those_of_other_projects_are() {
        let [one, two] = ["/r/src/One/One.csproj", "/r/lib/Two/Two.csproj"].map(Path::new);
        let of_two = |folder: &str| alike(Path::new(folder), one, two);
        assert_eq!(
            of_two("/r/artifacts/obj/One/"),
            Some(PathBuf::from("/r/artifacts/obj/Two"))
        );
        assert_eq!(
            of_two("/r/src/One/build"),
            Some(PathBuf::from("/r/lib/Two/build"))
        );
        // One folder for all, or one named by something else: ask.
        assert_eq!(of_two("/r/artifacts/obj"), None);
    }

    /// `OutputPath` is in many project files, and moves no `obj`.
    #[test]
    fn projects_no_file_moves_are_not_asked_about() {
        let root = std::env::temp_dir().join(format!("rustlyn-msbuild-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let project = root.join("App").join("App.csproj");
        std::fs::create_dir_all(project.parent().expect("a folder")).expect("created");
        let text = "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputPath>out</OutputPath></PropertyGroup></Project>";
        std::fs::write(&project, text).expect("written");
        assert_eq!(intermediate_folder(&project), root.join("App").join("obj"));
        assert!(
            kept(
                &project,
                "MSBuildProjectExtensionsPath",
                &files_of(&project)
            )
            .is_none()
        );
        let _ = std::fs::remove_dir_all(&root);
    }
}
