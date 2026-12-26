# Language server (`rustlyn-lsp`)

`rustlyn-lsp` is a Language Server Protocol (LSP 3.17 / 3.18) server for C# backed by
`rustlyn-ide`. It serves any LSP-capable editor over stdio on Windows, Linux, and macOS,
and optionally drives an out-of-process Roslyn source generator sidecar
([`tools/genhost`](../tools/genhost/README.md)) so real Roslyn source generators work
for both Unity and .NET SDK projects.

## Building and running

```sh
cargo build --release -p rustlyn-lsp

# Optional: build the Roslyn source generator sidecar (.NET 8+ runtime required)
dotnet build tools/genhost -c Release
```

Start the server over stdin/stdout:

```sh
target/release/rustlyn-lsp --stdio [OPTIONS]
```

### CLI options

| Flag | Description |
|---|---|
| `--stdio` | Communicate over stdin/stdout (default) |
| `--cache-dir <path>` | Keep the compilation and the index here, not in the workspace |
| `--generated-dir <path>` | Directory with pre-generated C# sources (`<assembly>/**/*.cs`) |
| `--genhost <path>` | Explicit path to `rustlyn-genhost` executable or `.dll` |
| `--log-level <level>` | Stderr log verbosity: `error`, `warn`, `info` (default), or `debug` |
| `-h`, `--help` | Print usage |
| `-V`, `--version` | Print version |

Without `--cache-dir`, everything Rustlyn keeps about a workspace is in the workspace,
where it goes when the project does:

* **Unity:** `Library/Rustlyn/`, with the generators' output in `Generated/`.
* **Anything else:** `obj/.rustlyn/` in the workspace root, with it in `generated/`. The
  .NET SDK compiles nothing from a folder whose name starts with a dot, even where a
  project in the root has moved its `obj`.

The folder has a `.gitignore` of its own. It may be deleted at any time, and is made
again. Only where the workspace cannot be written to is the cache outside:
`%LOCALAPPDATA%\rustlyn\cache\<hash>` on Windows, `$XDG_CACHE_HOME/rustlyn/<hash>` or
`~/.cache/rustlyn/<hash>` elsewhere. Earlier versions always kept it there; what they
left for a workspace is removed when it is opened.

Decompiled assemblies are the same for every project and are shared, in `assemblies/`
under that same folder outside.

## Threading and scheduling

`rustlyn-lsp` uses a dedicated multi-lane scheduler (`scheduler.rs`) so interactive
editor requests never stall behind background indexing, diagnostics, or compilation:

* **Lane 0 (event loop):** owns the stdio `lsp_server::Connection`, dispatches messages,
  tracks cancellation tokens, and never blocks on semantic work.
* **Lane 1a (interactive pool — 4 threads, 16 MiB stack):** exclusively handles
  latency-sensitive queries (`definition`, `typeDefinition`, `hover`, `completion`,
  `signatureHelp`, `documentSymbol`, `semanticTokens/*`, `formatting`, `codeAction`,
  `rename`, `selectionRange`, `inlayHint`, `documentHighlight`, virtual content).
* **Lane 1b (heavy pool — 2 threads, 16 MiB stack):** uses biased priority selection so
  user-initiated `textDocument/references` (with `partialResultToken`), call/type
  hierarchies, and `workspace/symbol` preempt background `references` (Code Vision),
  `implementation`, and pull/push diagnostics.
* **Lane 2 (background compiler/indexer — 1 thread, 16 MiB stack):** loads warm
  compilation snapshots, runs debounced incremental recompiles (250 ms after saves or
  watched-file changes), verifies warm snapshot freshness after a 3 s quiet window,
  refreshes the project index after a 12 s idle delay, and persists updated snapshots
  after a 3 s debounce.

## Supported LSP capabilities

* **Position encoding & line endings:** `utf-16` with full incremental text sync
  (`TextDocumentSyncKind::INCREMENTAL`) and transparent CRLF/LF adaptation when an
  editor sends LF-normalized buffers for CRLF files on disk.
* **Navigation:** `textDocument/definition`, `textDocument/typeDefinition`,
  `textDocument/implementation`, `textDocument/references` (streaming with
  `partialResultToken`), `textDocument/documentHighlight`, `textDocument/documentSymbol`
  (computed read-only via `Session::outline_text`), `workspace/symbol`.
* **Editing & intelligence:** `textDocument/hover`, `textDocument/completion` (with
  `completionItem/resolve`), `textDocument/signatureHelp`, `textDocument/inlayHint`,
  `textDocument/codeAction` (quick fixes, refactorings, organize imports, Fix All, with
  `codeAction/resolve`), `textDocument/prepareRename` & `textDocument/rename`,
  `textDocument/formatting`, `textDocument/rangeFormatting`,
  `textDocument/onTypeFormatting` (`;`, `}`, `\n`, `#`), `textDocument/selectionRange`.
* **Semantic tokens:** negotiates the legend against client capabilities; prefers
  range-only tokens (`textDocument/semanticTokens/range`) when the client advertises
  range support so `rustlyn-ide` binds only visible method bodies, falling back to
  `textDocument/semanticTokens/full` otherwise.
* **Hierarchies:** `textDocument/prepareCallHierarchy` (`incomingCalls` /
  `outgoingCalls`) and `textDocument/prepareTypeHierarchy` (`supertypes` / `subtypes`).
* **Diagnostics:** supports both LSP 3.17 pull diagnostics (`textDocument/diagnostic`
  with `workspace/diagnostic/refresh`) and debounced push diagnostics
  (`textDocument/publishDiagnostics`) for clients that do not advertise pull support.
* **File watching:** dynamically registers watchers for `**/*.cs`, `**/*.csproj`,
  `**/*.sln`, `**/*.slnx`, `**/*.asmdef`, `**/*.asmref`, `**/.editorconfig`,
  `Library/Bee/**/*.rsp`, and `Temp/GeneratedCode/**/*.cs` when the client supports
  dynamic registration.
* **Workspace scope commands (`workspace/executeCommand`):**
  * `openidea.workspace.coveredRoots`: returns workspace root URIs covered by the server.
  * `openidea.workspace.coveredFiles`: filters a list of candidate URIs to those covered
    by the server.

## Virtual documents (LSP 3.18)

When the client advertises `workspace.textDocumentContent`, `rustlyn-lsp` registers two
read-only virtual URI schemes served via `workspace/textDocumentContent`:

* `rustlyn-decompiled:///<Assembly>.cs` — metadata-as-source C# produced by
  `rustlyn-decompile` for referenced `.dll` assemblies. Go to definition, Find Usages,
  Implementations, Hover, and semantic tokens work inside decompiled documents.
* `rustlyn-generated:///<Assembly>/<Generator>/<File>.cs` — C# files produced by
  Roslyn source generators or built-in emulators. Resolution is restricted to validated
  `.cs` files under canonicalized generated-output roots (path traversal and non-`.cs`
  paths are rejected).

## Roslyn source generator sidecar (`rustlyn-genhost`)

When a workspace uses Roslyn source generators, `rustlyn-lsp` runs them out-of-process
through [`tools/genhost`](../tools/genhost/README.md) so generated types and members
appear in diagnostics, completion, hover, and navigation without a build by MSBuild or
Unity:

1. **Binary discovery order:** `--genhost <path>` → `RUSTLYN_GENHOST` environment
   variable → beside the `rustlyn-lsp` executable (`genhost/rustlyn-genhost[.exe|.dll]`
   or `rustlyn-genhost[.exe|.dll]`) → in-repo dev build output
   `tools/genhost/bin/{Release,Debug}/net8.0/`.
2. **Fallback:** if no `rustlyn-genhost` binary is found, `rustlyn-lsp` logs a note and
   falls back to `rustlyn-ide`'s built-in `Morpeh` emulator (and `--generated-dir` if
   supplied).
3. **Assembly discovery:** reads `Library/Bee/artifacts/<newest-dag>/*.rsp` for Unity
   projects (skipping assemblies without `-analyzer:`). For .NET SDK projects, the
   `.csproj`: its `<Analyzer>` items, the packages in `project.assets.json`, and
   projects referenced with `OutputItemType="Analyzer"`, once they are built. Where a
   repository moves `obj` (`BaseIntermediateOutputPath`, `UseArtifactsOutput`), MSBuild
   is asked where it is. Project assemblies run ahead of
   package assemblies (which run lazily when opened).
4. **Caching and lifecycle:** each assembly's output is in a folder of its name in the
   workspace's own cache (see above), with a `.rustlyn-stamp` beside it: a hash of its
   inputs (analyzers, sources, defines, language version, additional/config files,
   references). The sources are those of Unity's last build and those in the assembly's
   folders now, so a script Unity has not seen yet is generated for too. Fresh
   assemblies skip launching the sidecar altogether. The stamp is removed before code is
   written and comes last, so code without one is unfinished. When running, edits are
   debounced (300 ms) into incremental `updateFiles` requests, at most 4 assemblies
   remain resident in the sidecar at once, and the sidecar unloads automatically after
   5 minutes of idle time to reclaim all .NET RAM.
5. **Which code is compiled:** the server takes an assembly's code from its own folder,
   or from Unity's `Temp/GeneratedCode` where it has none, without asking for the stamp:
   until the sidecar is done with an edit no stamp matches. A session without a server
   does ask ([editor.md](editor.md#unity-source-generators)).
6. **Left out:** Unity's `MonoScriptInfoGenerator`, which writes a list of an assembly's
   scripts for the Unity editor. Nothing in the code names it, and for a large project
   it is one file of tens of megabytes.
