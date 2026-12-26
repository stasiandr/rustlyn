//! End-to-end tests for `rustlyn-genhost`: real `IIncrementalGenerator` execution,
//! non-locking DLL load on Windows, SHA-256 content-diff (`changed: false` vs `true`),
//! stale file removal, `.rustlyn-stamp` warm skip, lazy Unity package deferral,
//! idle auto-unload, and missing-genhost fallback.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use rustlyn_ide::generated_code::{self, AssemblyInputs, STAMP_FILE};
use rustlyn_lsp::genhost::{GenHostClient, GenHostHandle, GenHostLaunch, discover_genhost_binary};

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "rustlyn-genhost-e2e-{name}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("create parent");
        }
        std::fs::write(&path, content).expect("write file");
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Builds a tiny real Roslyn `IIncrementalGenerator` DLL into `dir/testgen/` that
/// generates `public const string GeneratedTag = "<ClassName>";` for every
/// partial class marked with `[AutoTag]`, and one named as Unity's generator of
/// the list of scripts, whose output nobody should see.
fn build_test_generator_dll(dir: &TempDir) -> PathBuf {
    dir.write(
        "testgen/NuGet.config",
        r#"<?xml version="1.0" encoding="utf-8"?>
<configuration>
  <packageSources>
    <clear />
    <add key="nuget.org" value="https://api.nuget.org/v3/index.json" />
  </packageSources>
</configuration>
"#,
    );
    let csproj = dir.write(
        "testgen/TestGen.csproj",
        r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>netstandard2.0</TargetFramework>
    <LangVersion>latest</LangVersion>
  </PropertyGroup>
  <ItemGroup>
    <PackageReference Include="Microsoft.CodeAnalysis.CSharp" Version="4.14.0" PrivateAssets="all" />
  </ItemGroup>
</Project>
"#,
    );
    dir.write(
        "testgen/AutoTagGenerator.cs",
        r#"using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;

[Generator(LanguageNames.CSharp)]
public sealed class AutoTagGenerator : IIncrementalGenerator
{
    public void Initialize(IncrementalGeneratorInitializationContext context)
    {
        var classes = context.SyntaxProvider.CreateSyntaxProvider(
            predicate: static (node, _) => node is ClassDeclarationSyntax c && c.AttributeLists.Count > 0,
            transform: static (ctx, _) =>
            {
                var cds = (ClassDeclarationSyntax)ctx.Node;
                bool hasAttr = cds.AttributeLists
                    .SelectMany(al => al.Attributes)
                    .Any(a => a.Name.ToString().Contains("AutoTag"));
                return hasAttr ? cds.Identifier.ValueText : null;
            })
            .Where(static name => name != null);

        context.RegisterSourceOutput(classes, static (spc, name) =>
        {
            spc.AddSource(
                name + ".AutoTag.g.cs",
                "public partial class " + name + " { public const string GeneratedTag = \"" + name + "\"; }\n");
        });
    }
}

namespace Unity.MonoScriptGenerator
{
    // By the name of the one Unity adds to every assembly, which the host leaves out.
    [Generator(LanguageNames.CSharp)]
    public sealed class MonoScriptInfoGenerator : IIncrementalGenerator
    {
        public void Initialize(IncrementalGeneratorInitializationContext context) =>
            context.RegisterPostInitializationOutput(static c =>
                c.AddSource("AssemblyMonoScriptTypes.generated.cs", "internal class Listed { }"));
    }
}
"#,
    );

    let output = Command::new("dotnet")
        .args([
            "build",
            &csproj.to_string_lossy(),
            "-c",
            "Release",
            "--nologo",
        ])
        .output()
        .expect("run dotnet build for test generator");
    assert!(
        output.status.success(),
        "failed to build test generator:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    dir.0
        .join("testgen")
        .join("bin")
        .join("Release")
        .join("netstandard2.0")
        .join("TestGen.dll")
}

fn ensure_genhost_built() -> GenHostLaunch {
    static BUILT: OnceLock<GenHostLaunch> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            if let Some(found) = discover_genhost_binary(None) {
                return found;
            }
            let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .and_then(Path::parent)
                .expect("crates/rustlyn-lsp has workspace root grandparent");
            let csproj = repo_root
                .join("tools")
                .join("genhost")
                .join("rustlyn-genhost.csproj");
            let output = Command::new("dotnet")
                .args([
                    "build",
                    &csproj.to_string_lossy(),
                    "-c",
                    "Release",
                    "--nologo",
                ])
                .output()
                .expect("run dotnet build for tools/genhost");
            assert!(
                output.status.success(),
                "failed to build rustlyn-genhost:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            discover_genhost_binary(None)
                .expect("rustlyn-genhost must be discoverable after dotnet build -c Release")
        })
        .clone()
}

#[test]
fn genhost_load_update_content_diff_non_locking_and_unload() {
    let dir = TempDir::new("protocol");
    let gen_dll = build_test_generator_dll(&dir);
    assert!(gen_dll.is_file(), "TestGen.dll built");

    let attr_src = dir.write(
        "src/Attr.cs",
        "public sealed class AutoTagAttribute : System.Attribute { }\n",
    );
    let foo_src = dir.write(
        "src/Foo.cs",
        "[AutoTag]\npublic partial class Foo { public int Body() => 1; }\n",
    );
    let out_dir = dir.0.join("out");

    let launch = ensure_genhost_built();
    let mut client = GenHostClient::spawn(&launch).expect("spawn rustlyn-genhost");

    let spec = AssemblyInputs {
        name: "TestAsm".to_owned(),
        described_by: dir.0.join("TestAsm.rsp"),
        lang_version: Some("latest".to_owned()),
        nullable: None,
        defines: Vec::new(),
        sources: vec![attr_src.clone(), foo_src.clone()],
        references: Vec::new(),
        analyzers: vec![gen_dll.clone()],
        additional_files: Vec::new(),
        analyzer_config_files: Vec::new(),
        priority: 0,
        unbuilt: Vec::new(),
    };

    // 1. Initial loadAssembly -> generates Foo.AutoTag.g.cs.
    let resp1 = client.load_assembly(&spec, &out_dir).expect("loadAssembly");
    assert!(resp1.ok, "loadAssembly error: {resp1:?}");
    assert_eq!(resp1.generated_count, 1, "{resp1:?}");
    assert!(resp1.changed, "{resp1:?}");
    let gen_file = out_dir.join("AutoTagGenerator").join("Foo.AutoTag.g.cs");
    assert!(
        gen_file.is_file(),
        "expected generated file at {}",
        gen_file.display()
    );
    assert!(
        std::fs::read_to_string(&gen_file)
            .expect("read generated")
            .contains("GeneratedTag = \"Foo\"")
    );

    assert!(
        !out_dir.join("MonoScriptInfoGenerator").exists(),
        "Unity's list of scripts is not generated"
    );

    // 2. Verify analyzer DLL is NOT locked on Windows while loaded in collectible ALC.
    let open_rw = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&gen_dll);
    assert!(
        open_rw.is_ok(),
        "analyzer DLL must not be file-locked by rustlyn-genhost: {open_rw:?}"
    );
    drop(open_rw);

    // 3. updateFiles editing ONLY a method body -> generated output identical -> `changed: false`!
    let resp2 = client
        .update_files(
            "TestAsm",
            vec![(
                foo_src.clone(),
                Some(
                    "[AutoTag]\npublic partial class Foo { public int Body() => 42; }\n".to_owned(),
                ),
            )],
            Vec::new(),
        )
        .expect("updateFiles body edit");
    assert!(resp2.ok, "{resp2:?}");
    assert!(
        !resp2.changed,
        "method body edit should keep changed=false: {resp2:?}"
    );
    assert!(resp2.changed_files.is_empty());
    assert!(resp2.removed_files.is_empty());

    // 4. updateFiles adding a second `[AutoTag]` class -> `changed: true`, 2 generated files.
    let bar_src = dir.write("src/Bar.cs", "[AutoTag]\npublic partial class Bar { }\n");
    let resp3 = client
        .update_files(
            "TestAsm",
            vec![(
                bar_src.clone(),
                Some("[AutoTag]\npublic partial class Bar { }\n".to_owned()),
            )],
            Vec::new(),
        )
        .expect("updateFiles add Bar");
    assert!(resp3.ok, "{resp3:?}");
    assert!(resp3.changed, "{resp3:?}");
    assert_eq!(resp3.generated_count, 2);
    let bar_gen = out_dir.join("AutoTagGenerator").join("Bar.AutoTag.g.cs");
    assert!(bar_gen.is_file());

    // 5. updateFiles removing Bar.cs -> stale Bar.AutoTag.g.cs removed from disk.
    let resp4 = client
        .update_files("TestAsm", Vec::new(), vec![bar_src])
        .expect("updateFiles remove Bar");
    assert!(resp4.ok, "{resp4:?}");
    assert!(resp4.changed, "{resp4:?}");
    assert_eq!(resp4.generated_count, 1);
    assert_eq!(resp4.removed_files.len(), 1);
    assert!(!bar_gen.exists(), "stale generated file should be deleted");

    // 6. Unload + clean shutdown.
    let resp5 = client.unload_assembly("TestAsm").expect("unloadAssembly");
    assert!(resp5.ok);
    client.shutdown();
}

#[test]
fn supervisor_stamp_caching_idle_unload_and_missing_binary_fallback() {
    let dir = TempDir::new("supervisor");

    // 1. Missing binary -> graceful None fallback.
    let missing = dir.0.join("does-not-exist-genhost.exe");
    let none = GenHostHandle::start(
        dir.0.clone(),
        dir.0.join("cache"),
        Some(&missing),
        Duration::from_secs(60),
        None,
        || {},
    );
    assert!(
        none.is_none(),
        "missing genhost binary should gracefully fall back"
    );

    // 2. Unity `.rsp` fixture -> cold StartupCheck runs genhost for project assemblies
    //    into the project's folder of generated code (writing `.g.cs` + `.rustlyn-stamp`),
    //    defers `Library/PackageCache` package assemblies until `notify_file_opened`,
    //    idles out after 250ms, and second supervisor skips launch due to fresh `.rustlyn-stamp`.
    let gen_dll = build_test_generator_dll(&dir);
    dir.write(
        "ProjectSettings/ProjectVersion.txt",
        "m_EditorVersion: 6000.0.1f1\n",
    );
    let attr_src = dir.write(
        "Assets/Attr.cs",
        "public sealed class AutoTagAttribute : System.Attribute { }\n",
    );
    let foo_src = dir.write("Assets/Foo.cs", "[AutoTag]\npublic partial class Foo { }\n");
    dir.write(
        "Library/Bee/artifacts/1300b0aE.dag/Assembly-CSharp.rsp",
        &format!(
            "-out:\"Library/Bee/artifacts/1300b0aE.dag/Assembly-CSharp.dll\"\n\
             -langversion:9.0\n\
             -analyzer:\"{}\"\n\
             \"{}\"\n\
             \"{}\"\n",
            gen_dll.display(),
            attr_src.display(),
            foo_src.display(),
        ),
    );

    let pkg_attr_src = dir.write(
        "Library/PackageCache/com.example.pkg@1.0.0/Attr.cs",
        "public sealed class AutoTagAttribute : System.Attribute { }\n",
    );
    let pkg_foo_src = dir.write(
        "Library/PackageCache/com.example.pkg@1.0.0/PkgFoo.cs",
        "[AutoTag]\npublic partial class PkgFoo { }\n",
    );
    dir.write(
        "Library/Bee/artifacts/1300b0aE.dag/Example.Pkg.rsp",
        &format!(
            "-out:\"Library/Bee/artifacts/1300b0aE.dag/Example.Pkg.dll\"\n\
             -langversion:9.0\n\
             -analyzer:\"{}\"\n\
             \"{}\"\n\
             \"{}\"\n",
            gen_dll.display(),
            pkg_attr_src.display(),
            pkg_foo_src.display(),
        ),
    );

    let generated = generated_code::folder(&dir.0);
    let _ = ensure_genhost_built();
    let hits = Arc::new(AtomicUsize::new(0));
    let hits_cb = hits.clone();
    let mut handle = GenHostHandle::start(
        dir.0.clone(),
        generated.clone(),
        None,
        Duration::from_millis(250),
        None,
        move || {
            hits_cb.fetch_add(1, Ordering::SeqCst);
        },
    )
    .expect("supervisor starts with built rustlyn-genhost");
    handle.startup_check();

    let deadline = Instant::now() + Duration::from_secs(30);
    while hits.load(Ordering::SeqCst) == 0 && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(25));
    }
    assert_eq!(
        hits.load(Ordering::SeqCst),
        1,
        "cold startup should notify once for project assembly"
    );
    assert!(generated.join("Assembly-CSharp").join(STAMP_FILE).is_file());
    assert!(
        generated
            .join("Assembly-CSharp")
            .join("AutoTagGenerator")
            .join("Foo.AutoTag.g.cs")
            .is_file()
    );
    // Package assembly under `Library/PackageCache` must stay deferred on startup.
    assert!(
        !generated.join("Example.Pkg").exists(),
        "Unity package assembly should be deferred until a file in it is opened"
    );

    // Opening a file in the deferred package assembly triggers lazy generation.
    handle.notify_file_opened(pkg_foo_src);
    let lazy_deadline = Instant::now() + Duration::from_secs(30);
    while hits.load(Ordering::SeqCst) < 2 && Instant::now() < lazy_deadline {
        std::thread::sleep(Duration::from_millis(25));
    }
    assert_eq!(
        hits.load(Ordering::SeqCst),
        2,
        "opening a file in a deferred package assembly should generate lazily"
    );
    assert!(generated.join("Example.Pkg").join(STAMP_FILE).is_file());
    assert!(
        generated
            .join("Example.Pkg")
            .join("AutoTagGenerator")
            .join("PkgFoo.AutoTag.g.cs")
            .is_file()
    );

    // Wait past idle timeout (250ms) to exercise idle auto-unload cleanly.
    std::thread::sleep(Duration::from_millis(450));
    handle.shutdown();

    // Second startup with fresh `.rustlyn-stamp`: should NOT fire callback or re-run genhost.
    let warm_hits = Arc::new(AtomicUsize::new(0));
    let warm_cb = warm_hits.clone();
    let mut warm_handle = GenHostHandle::start(
        dir.0.clone(),
        generated,
        None,
        Duration::from_secs(60),
        None,
        move || {
            warm_cb.fetch_add(1, Ordering::SeqCst);
        },
    )
    .expect("warm supervisor");
    warm_handle.startup_check();
    std::thread::sleep(Duration::from_millis(300));
    assert_eq!(
        warm_hits.load(Ordering::SeqCst),
        0,
        "fresh .rustlyn-stamp should skip genhost execution"
    );
    warm_handle.shutdown();

    // A script written while no server ran, in no list of Unity's yet: the
    // code is generated again, with that script among the sources.
    dir.write(
        "Assets/New/Bar.cs",
        "[AutoTag]\npublic partial class Bar { }\n",
    );
    let mut handle = GenHostHandle::start(
        dir.0.clone(),
        generated_code::folder(&dir.0),
        None,
        Duration::from_secs(60),
        None,
        || {},
    )
    .expect("supervisor");
    handle.startup_check();
    let bar = generated_code::folder(&dir.0)
        .join("Assembly-CSharp")
        .join("AutoTagGenerator")
        .join("Bar.AutoTag.g.cs");
    wait_for(|| bar.is_file());

    // And one written while it runs, which the client's watcher reports.
    let baz = dir.write(
        "Assets/New/Baz.cs",
        "[AutoTag]\npublic partial class Baz { }\n",
    );
    handle.notify_files_changed(vec![baz], false);
    wait_for(|| bar.with_file_name("Baz.AutoTag.g.cs").is_file());
    let fresh = || {
        let assembly = &generated_code::assemblies(&dir.0)[0];
        let folder = generated_code::folder(&dir.0).join(&assembly.name);
        generated_code::written_stamp(&folder) == Some(generated_code::stamp(&dir.0, assembly))
    };
    wait_for(fresh);
    handle.shutdown();
}

/// The packages of a project whose `obj` is not in its folder are found where
/// MSBuild says it is, and what a build writes there is not compiled.
#[test]
fn a_moved_obj_is_found_and_not_compiled() {
    let moves = [
        "<BaseIntermediateOutputPath>build/</BaseIntermediateOutputPath>",
        "<UseArtifactsOutput>true</UseArtifactsOutput>",
    ];
    for (index, moved) in moves.into_iter().enumerate() {
        let dir = TempDir::new(&format!("moved-{index}"));
        let props = format!("<Project><PropertyGroup>{moved}</PropertyGroup></Project>");
        dir.write("App/Directory.Build.props", &props);
        let project = dir.write(
            "App/App.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net8.0</TargetFramework></PropertyGroup>
  <ItemGroup><PackageReference Include="Microsoft.CodeAnalysis.CSharp" Version="4.14.0" /></ItemGroup>
</Project>
"#,
        );
        let source = dir.write(
            "App/Foo.cs",
            "class Foo { Microsoft.CodeAnalysis.CSharp.CSharpSyntaxTree Tree; }\n",
        );
        let output = Command::new("dotnet")
            .args(["build", &project.to_string_lossy(), "--nologo"])
            .output()
            .expect("run dotnet build");
        assert!(output.status.success(), "{moved}: {output:?}");

        let session = rustlyn_ide::Session::new(&dir.0, None, Vec::new());
        let mut files = rustlyn_lsp::workspace_scan::discover_cs_files(&dir.0);
        files.sort();
        session.compile(&files);
        let semantic = session.semantic().expect("compiled");
        assert_eq!(semantic.paths(), [source.as_path()], "{moved}");
        let found = session.diagnostics(&source, None).expect("answered");
        let errors: Vec<_> = found
            .items
            .iter()
            .filter(|item| item.severity == 3)
            .collect();
        assert!(errors.is_empty(), "{moved}: {errors:?}");
    }
}

fn wait_for(condition: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(30);
    while !condition() {
        assert!(Instant::now() < deadline, "it did not happen");
        std::thread::sleep(Duration::from_millis(25));
    }
}

/// A solution whose generator is one of its projects, referenced as an
/// analyzer: run as soon as it is built, into the solution's own folder.
#[test]
fn a_generator_of_the_solution_runs_for_the_projects_that_reference_it() {
    let dir = TempDir::new("solution");
    build_test_generator_dll(&dir);
    dir.write(
        "App/App.csproj",
        r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net8.0</TargetFramework></PropertyGroup>
  <ItemGroup>
    <ProjectReference Include="..\testgen\TestGen.csproj" OutputItemType="Analyzer" ReferenceOutputAssembly="false" />
  </ItemGroup>
</Project>
"#,
    );
    dir.write(
        "App/Foo.cs",
        "public sealed class AutoTagAttribute : System.Attribute { }\n[AutoTag] public partial class Foo { }\n",
    );
    let _ = ensure_genhost_built();
    let mut handle = GenHostHandle::start(
        dir.0.clone(),
        generated_code::folder(&dir.0),
        None,
        Duration::from_secs(60),
        None,
        || {},
    )
    .expect("supervisor");
    handle.startup_check();
    let written = dir
        .0
        .join("obj/.rustlyn/generated/App/AutoTagGenerator/Foo.AutoTag.g.cs");
    wait_for(|| written.is_file());
    handle.shutdown();
}
