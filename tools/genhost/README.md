# `rustlyn-genhost` — Roslyn source generator sidecar

`rustlyn-genhost` is a small .NET 8 process (`RollForward=Major`, using
`Microsoft.CodeAnalysis.CSharp` 4.14.0) driven by `rustlyn-lsp` over stdin/stdout
newline-delimited JSON (NDJSON). It executes real Roslyn `ISourceGenerator` and
`IIncrementalGenerator` analyzers for Unity and .NET SDK projects and writes their
generated `.cs` output to disk for `rustlyn-ide` to compile.

## Building

Requires the .NET 8 (or newer) SDK:

```sh
dotnet build tools/genhost -c Release
```

The built executable and DLL land in `tools/genhost/bin/Release/net8.0/`. `rustlyn-lsp`
discovers this path automatically in a repository checkout, or you can pass it explicitly
with `--genhost <path>` or `RUSTLYN_GENHOST`.

## Running and flags

```sh
rustlyn-genhost [--parent-pid <pid>]
```

When `--parent-pid` is provided, a background watchdog thread monitors the parent
process and terminates the sidecar if the parent exits unexpectedly.

## NDJSON protocol

Each line on stdin is a JSON request object (`id`, `cmd`, and command-specific fields);
each line on stdout is a JSON response (`id`, `ok`, optional `error`, `generatedCount`,
`changed`, `changedFiles`, `removedFiles`, `elapsedMs`, `warnings`):

* `loadAssembly`: loads metadata references (shared across assemblies via
  `MetadataCache`), parses source trees, loads analyzer DLLs into a collectible
  non-locking `AssemblyLoadContext` (`NonLockingAnalyzerLoadContext`, copying DLL bytes
  in memory so analyzer files on disk are never locked on Windows), leaves out Unity's
  `MonoScriptInfoGenerator` (a list of scripts for the Unity editor, named by no code), runs
  `CSharpGeneratorDriver`, and atomically writes only content-changed `.cs` files into
  `outputDir` (deleting stale ones).
* `updateFiles`: applies deduplicated last-write-wins source updates and removals
  incrementally to the loaded `CSharpCompilation`, re-runs the generator driver, and
  returns the list of changed and removed generated files.
* `unloadAssembly`: drops an assembly's compilation, driver, and collectible
  `AssemblyLoadContext` to reclaim memory.
* `shutdown`: unloads all loaded assemblies and exits with code 0.

## Testing

The end-to-end tests in `crates/rustlyn-lsp/tests/genhost_e2e.rs` automatically build
`tools/genhost` and a sample Roslyn incremental generator, then test `loadAssembly`,
`updateFiles`, content diffing, non-locking DLL loads, `.rustlyn-stamp` caching, idle
unloading, and missing-binary fallback:

```sh
cargo test -p rustlyn-lsp --test genhost_e2e
```
