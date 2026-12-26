//! A compilation: the syntax trees, the symbols they declare, and the answers
//! that need all of them at once.

use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, RwLock};
use std::thread::ThreadId;

use rustlyn_diagnostics::Diagnostic;
use rustlyn_syntax::{LanguageVersion, ParseOptions, SyntaxTree, parse, parse_with};
use rustlyn_text::{SourceText, TextSpan};

use crate::binder::Import;
use crate::bound::ConstantValue;
use crate::corlib::{CORLIB_SOURCE, SpecialType};
use crate::declarations::{Declarations, DeclaringNodes};
use crate::declare::{Declared, Declarer, TreeFacts, TreeSource};
use crate::headers::Headers;
use crate::metadata::{Loaded, Reference};
use crate::symbol::{Accessibility, Modifiers, SymbolId, SymbolKind, Symbols, TypeKind};
use crate::trees::Trees;
use crate::types::Type;

/// A diagnostic together with the file it belongs to.
///
/// A [`Diagnostic`] carries only a span, which is enough inside one file and
/// not enough across several.
#[derive(Clone, Debug)]
pub struct CompilationDiagnostic {
    pub tree: usize,
    pub diagnostic: Diagnostic,
}

/// Where a scope's `using` directives are: the tree, and the span and kind
/// of the node that holds them.
pub(crate) type ImportsKey = (usize, TextSpan, rustlyn_syntax::SyntaxKind);

/// How a compilation is to be built, as the command line sets it: the
/// counterpart of Roslyn's `CSharpCompilationOptions`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CompilationOptions {
    /// The type whose `Main` starts the program (`/main:`), when more than
    /// one type has one.
    pub main_type_name: Option<String>,
    /// Whether integer arithmetic outside any `checked`/`unchecked` is
    /// checked (`/checked`).
    pub check_overflow: bool,
    /// Whether the code is optimized (`/optimize`).
    pub optimize: bool,
    /// Whether `unsafe` code is allowed (`/unsafe`).
    pub allow_unsafe: bool,
    /// Whether reference types are annotated where no `#nullable` says
    /// otherwise (`/nullable:enable` or `/nullable:annotations`): `string`
    /// is then not null and `string?` may be.
    pub nullable_annotations: bool,
    /// Whether a `readonly` field may be written outside its type's
    /// constructors — what a hot patch does, a constructor patched being a
    /// static method of another assembly. The runtime does not hold a
    /// store to an `initonly` field against it; only C# does.
    pub writes_readonly_fields: bool,
    /// The warnings turned off everywhere (`/nowarn:`).
    pub suppressed_warnings: crate::WarningCodes,
}

/// Everything being compiled together.
#[derive(Debug)]
pub struct Compilation {
    pub(crate) trees: Trees,
    /// The trees that hold a `global using`, which every other tree sees.
    /// Kept so that working the imports out does not mean parsing every
    /// file of a compilation read back from disk.
    pub(crate) global_using_trees: Vec<usize>,
    pub(crate) symbols: Symbols,
    pub(crate) global: SymbolId,
    pub(crate) diagnostics: Vec<CompilationDiagnostic>,
    /// How many entries at the front of `diagnostics` came from syntax
    /// (ordered by tree index), before declaration diagnostics begin. Stored
    /// explicitly so incremental replacement does not need to parse every
    /// untouched tree to find the boundary.
    pub(crate) syntax_diagnostic_count: usize,
    /// Each special type, by its discriminant.
    pub(crate) special_types: [Option<SymbolId>; SpecialType::ALL.len()],
    /// What each of [`WELL_KNOWN`] names, found once when the compilation is
    /// made: these are asked for millions of times — `System.Object` at
    /// every step of every inheritance walk — and from every thread at
    /// once, which a cache behind a lock turns into a queue.
    pub(crate) well_known: [Option<SymbolId>; WELL_KNOWN.len()],
    pub(crate) declarations: Declarations,
    pub(crate) declaration_nodes: DeclaringNodes,
    /// The class declared for each anonymous object shape, by property names.
    pub(crate) anonymous_types: HashMap<Vec<String>, SymbolId>,
    /// How many of the trees are the synthesised core library, which come
    /// first and are not the user's code.
    pub(crate) corlib_trees: usize,
    /// The types of symbols that came from an assembly rather than from
    /// syntax, which is where their types have to live: there is no tree for a
    /// [`TypeSyntaxRef`] to point into.
    ///
    /// [`TypeSyntaxRef`]: crate::symbol::TypeSyntaxRef
    pub(crate) loaded: Loaded,
    /// The first symbol a referenced assembly contributed. Everything from
    /// here up came out of metadata, which is the cheapest way to ask.
    pub(crate) metadata_floor: usize,
    /// The first symbol past those: from here on they are the source's
    /// again, declared since by the files edited ([`crate::splice`]).
    pub(crate) metadata_end: usize,
    /// What each type extends and implements, worked out once.
    ///
    /// This is a property of the compilation and not of whoever asked, so it
    /// lives here rather than in a [`Binder`]: a binder is made per file, and
    /// a thousand files asking a thousand times what `SyntaxNode` derives from
    /// is a thousand times too many.
    ///
    /// [`Binder`]: crate::Binder
    pub(crate) base_types: SymbolCache<Vec<Type>>,
    /// The types whose base types are being worked out right now, which is how
    /// `class A : A` stops instead of recursing.
    ///
    /// Per thread: an editor asks from several at once, and a type another
    /// thread happens to be resolving is not a cycle on this one.
    pub(crate) resolving: Mutex<HashSet<(ThreadId, SymbolId)>>,
    /// The `using` directives of each scope, resolved once, by the tree, the
    /// span and the kind of the node they are in: a file that is one
    /// namespace declaration and nothing else has a compilation unit of the
    /// very span of the declaration, and the two have `using`s of their own.
    pub(crate) imports: RwLock<HashMap<ImportsKey, Vec<Import>>>,
    /// The `global using` directives of every file, resolved once.
    pub(crate) global_imports: RwLock<Option<Vec<Import>>>,
    /// Which `op_Implicit` takes one type to another, worked out once.
    ///
    /// The question is asked for every conversion that nothing standard
    /// covers, which in a large compilation is most of the failures, and the
    /// answer is usually that there is none.
    pub(crate) conversions: RwLock<HashMap<(Type, Type), Option<SymbolId>>>,
    /// The value of every `const` field and enum member asked about so far.
    ///
    /// An enum member with no initializer is one more than the member before
    /// it, so working one out means working out every member before it — and
    /// each of those means binding an initializer, which may name another
    /// member and start the walk again. Roslyn's `UnaryOperatorKind` has four
    /// hundred members written in terms of each other, and without this it
    /// takes longer to emit that one file than to emit eight hundred others.
    pub(crate) constants: RwLock<HashMap<SymbolId, Option<ConstantValue>>>,
    /// The circles of constants defined in terms of themselves; see
    /// [`Self::note_circular_constants`].
    pub(crate) circular_constants: RwLock<std::collections::BTreeSet<Vec<SymbolId>>>,
    /// Every extension method, by name.
    ///
    /// An extension method is found by the name at the call site rather than
    /// by the type of the receiver, so this is the only index that helps: the
    /// scope rules then cut the list down to what the file can see.
    pub(crate) extensions: HashMap<String, Vec<SymbolId>>,
    /// The properties, indexers and static methods of extension blocks
    /// (C# 14), by name.
    pub(crate) extension_members: HashMap<String, Vec<SymbolId>>,
    /// Every declaration of the source marked `[Obsolete]`, found once
    /// when a body first asks.
    pub(crate) obsolete: std::sync::OnceLock<crate::obsolete::Notices>,
    /// What each metadata name asked about so far names.
    ///
    /// `System.Object` is asked for at every step of every inheritance walk;
    /// splitting the name and walking the namespaces each time was most of
    /// what binding a file full of overloads cost.
    pub(crate) metadata_names: RwLock<HashMap<String, Option<SymbolId>>>,
    /// Whether one type derives from or implements another, once walked.
    pub(crate) inheritance: RwLock<HashMap<(Type, Type), bool>>,
    /// Every type a declaration derives from or implements, however far up,
    /// in terms of its own type parameters; see
    /// [`Binder::all_bases_of`](crate::Binder::all_bases_of).
    pub(crate) all_bases: RwLock<HashMap<SymbolId, std::sync::Arc<[Type]>>>,
    /// The type each extension block (C# 14) extends, by where it is
    /// written: a lookup asks it of every block in scope that declares a
    /// member of the name.
    pub(crate) extended_types: RwLock<HashMap<crate::symbol::Location, Type>>,
    /// Whether one type converts implicitly to another, once classified.
    /// Overload resolution asks the same pairs over and over: every
    /// argument against every parameter of every candidate.
    pub(crate) implicit_conversions: RwLock<HashMap<(Type, Type), bool>>,
    /// The declared type of each source symbol asked about so far.
    ///
    /// Resolving one means finding its syntax from the root of its tree and
    /// rebuilding the scopes around it; a parameter's type is asked for at
    /// every call that considers its method, which is every call by that
    /// name.
    pub(crate) symbol_types: SymbolCache<Type>,
    /// The delegate types bodies have needed synthesized so far.
    pub(crate) anonymous_delegates: Mutex<crate::delegates::AnonymousDelegates>,
    /// How the compilation is to be built.
    pub(crate) options: CompilationOptions,
    /// The `[OverloadResolutionPriority]` of every member of the source that
    /// has one, found when overload resolution first asks.
    pub(crate) priorities: std::sync::OnceLock<crate::source_table::SourceTable<i32>>,
    /// Direct source derivation edges: each base type mapped to the source
    /// types that directly extend or implement it. Persisted in snapshots and
    /// maintained incrementally so hierarchy and reference-cascade queries do
    /// not scan every type in the project on demand.
    pub(crate) source_derivation: std::sync::OnceLock<HashMap<SymbolId, Vec<SymbolId>>>,
    /// Direct metadata derivation edges built on demand from `loaded.bases`,
    /// used only when walking transitive derived source types of a metadata
    /// base type.
    pub(crate) metadata_derivation: std::sync::OnceLock<HashMap<SymbolId, Vec<SymbolId>>>,
    /// Which of the assemblies the compilation was made as each tree goes
    /// into, as an index into those names, for an editor compiling several
    /// projects at once. A tree past the end, or at `u16::MAX`, is any of
    /// them.
    pub(crate) tree_assemblies: Vec<u16>,
    /// Which assemblies of those the compilation was made as each one
    /// references, by index (see [`Compilation::set_assembly_references`]).
    pub(crate) assembly_references: Vec<Vec<u16>>,
    /// Whether code of an assembly sees a namespace, once worked out.
    pub(crate) namespaces_seen: RwLock<HashMap<(SymbolId, u16), bool>>,
    /// Which assemblies each one shows its source's internals to, by index.
    pub(crate) source_friends: Vec<Vec<u16>>,
    /// The precompiled assemblies each assembly references, by lowercased
    /// file stem (see [`Compilation::set_metadata_references`]).
    pub(crate) metadata_references: Vec<Vec<String>>,
    /// Which assemblies annotate their reference types where no `#nullable`
    /// says (see [`Compilation::set_assembly_nullable`]).
    pub(crate) assembly_nullable: Vec<bool>,
    /// More assemblies a tree goes into besides its own, by tree: generated
    /// code several assemblies had a copy of.
    pub(crate) tree_assemblies_also: HashMap<usize, Vec<u16>>,
}

impl Compilation {
    /// The same compilation, built with `options`.
    #[must_use]
    pub fn with_options(mut self, options: CompilationOptions) -> Self {
        self.options = options;
        self
    }

    /// How the compilation is to be built.
    #[must_use]
    pub const fn options(&self) -> &CompilationOptions {
        &self.options
    }

    /// The version of C# the compilation is held to: that of its source
    /// files (Roslyn requires them all to agree), or the latest when it has
    /// none.
    #[must_use]
    pub fn language_version(&self) -> LanguageVersion {
        self.trees
            .language_version(self.corlib_trees)
            .unwrap_or_default()
    }

    /// The name a type has in metadata: `List`1` for `List<T>`, and for a
    /// file-local type that name after `<File>F<hash>__`, the file's name
    /// and the SHA-256 of its path — Roslyn's
    /// `MakeFileTypeMetadataNamePrefix`, which keeps two files' `file
    /// class C` apart.
    #[must_use]
    pub fn metadata_name_of(&self, id: SymbolId) -> String {
        let symbol = self.symbols.get(id);
        let name = symbol.metadata_name();
        let Some(tree) = self.symbols.file_of(id) else {
            return name;
        };
        let path = self.trees.source(tree).map_or("", SourceText::name);
        let file = path.rsplit(['/', '\\']).next().unwrap_or_default();
        let stem = file.rfind('.').map_or(file, |dot| &file[..dot]);
        let mut prefix = String::from("<");
        prefix.extend(
            stem.chars()
                .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' }),
        );
        prefix.push_str(">F");
        for byte in crate::sha256::sha256(path.as_bytes()) {
            prefix.push_str(&format!("{byte:02X}"));
        }
        format!("{prefix}__{name}")
    }

    /// Compiles `trees` against the synthesised core library.
    #[must_use]
    pub fn create(trees: Vec<SyntaxTree>) -> Self {
        let corlib = parse(SourceText::new("<corlib>", CORLIB_SOURCE));
        let mut all = vec![corlib];
        all.extend(trees);
        Self::build(all, 1, &[], &[], &[])
    }

    /// Compiles `trees` against real assemblies rather than the synthesised
    /// core library.
    ///
    /// This is what a compiler actually does: `System.Object` is not a piece
    /// of source it knows by heart, it is a row in a table in a file the user
    /// named on the command line.
    #[must_use]
    pub fn create_with_references(trees: Vec<SyntaxTree>, references: &[&[u8]]) -> Self {
        Self::build(trees, 0, references, &[], &[])
    }

    /// The same, for an assembly that will be named `name`: a reference that
    /// names it in an `[InternalsVisibleTo]` shows it its internal types and
    /// members, as it would its own.
    #[must_use]
    pub fn create_with_references_as(
        trees: Vec<SyntaxTree>,
        references: &[&[u8]],
        name: &str,
    ) -> Self {
        Self::build(trees, 0, references, &[], &[name])
    }

    /// The same, for source that goes into any of several assemblies, as an
    /// editor compiling every project of a solution at once does: a
    /// reference that names one of them in an `[InternalsVisibleTo]` shows
    /// its internals to all of the source, as each project's internals are
    /// already seen by the others there.
    #[must_use]
    pub fn create_with_references_as_any(
        trees: Vec<SyntaxTree>,
        references: &[&[u8]],
        names: &[&str],
    ) -> Self {
        Self::build(trees, 0, references, &[], names)
    }

    /// The same, with the `extern alias` names each reference is given, in
    /// the same order (`/r:A=x.dll`). A reference given none is seen from
    /// the global namespace, as any other is.
    #[must_use]
    pub fn create_with_aliased_references(
        trees: Vec<SyntaxTree>,
        references: &[&[u8]],
        aliases: &[Vec<String>],
    ) -> Self {
        Self::build(trees, 0, references, aliases, &[])
    }

    /// The namespace an `extern alias` names, where a reference was given it.
    #[must_use]
    pub fn extern_alias(&self, name: &str) -> Option<SymbolId> {
        self.loaded.extern_aliases.get(name).copied()
    }

    /// Compiles `trees` on their own, for tests that want to see exactly what
    /// the source declares.
    #[must_use]
    pub fn create_without_corlib(trees: Vec<SyntaxTree>) -> Self {
        Self::build(trees, 0, &[], &[], &[])
    }

    /// Compiles one snippet, the shortest path from text to symbols.
    #[must_use]
    pub fn from_source(text: &str) -> Self {
        Self::create(vec![parse(SourceText::new("Program.cs", text))])
    }

    /// Parses `sources` and compiles them against real assemblies, as
    /// [`Compilation::create_with_references`] does with trees already parsed.
    ///
    /// Files are parsed on worker threads within a bounded sliding window and
    /// each syntax tree is released as soon as its declarations are recorded,
    /// keeping peak syntax-tree memory to tens of megabytes on large projects.
    ///
    /// # Panics
    ///
    /// Panics where parsing a file does, or where a thread cannot be started.
    #[must_use]
    pub fn parse_with_references(
        sources: Vec<SourceText>,
        options: &ParseOptions,
        references: &[&[u8]],
    ) -> Self {
        let shared = std::sync::Arc::new(options.clone());
        let paired = sources
            .into_iter()
            .map(|source| (source, shared.clone()))
            .collect();
        Self::parse_with_options_and_references_as_any(paired, references, &[])
    }

    /// Streams `sources` (each paired with its assembly's [`ParseOptions`])
    /// through a bounded parse window and compiles them against real
    /// assemblies for any of `names` (for `[InternalsVisibleTo]`).
    ///
    /// # Panics
    ///
    /// Panics where parsing a file does.
    #[must_use]
    pub fn parse_with_options_and_references_as_any(
        sources: Vec<(SourceText, std::sync::Arc<ParseOptions>)>,
        references: &[&[u8]],
        names: &[&str],
    ) -> Self {
        let queue = ParseQueue::new(sources);
        let parsing = crate::timing::phase("parse and declare");
        let declared = std::thread::scope(|scope| {
            // This thread declares, and parses too whenever the file it is
            // up to is not ready, so one core fewer parses throughout.
            for _ in 0..crate::parallel::threads().saturating_sub(1).max(1) {
                // A thread that cannot be started is done without: this
                // one parses whatever no other has.
                let _ = crate::parallel::spawn_scoped(scope, crate::parallel::PARSE_STACK, || {
                    || while queue.parse_next() {}
                });
            }
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let mut declarer = Declarer::new(TreeSource::Parsing(&queue));
                declarer.declare_all();
                Declared::from(declarer)
            }));
            // Always wake and terminate workers even if declaring panicked.
            queue.cancel();
            result
        });
        drop(parsing);
        // A file that did not parse is the first thing to report; the
        // declarations stopping at its empty slot is only a consequence.
        if let Some(panic) = lock(&queue.failure).take() {
            std::panic::resume_unwind(panic);
        }
        let declared = declared.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        let trees = Trees::declared(queue.into_sources());
        Self::assemble_trees(trees, 0, references, &[], declared, names)
    }

    pub(crate) fn build(
        trees: Vec<SyntaxTree>,
        corlib_trees: usize,
        references: &[&[u8]],
        aliases: &[Vec<String>],
        names: &[&str],
    ) -> Self {
        let declaring = crate::timing::phase("declare");
        let gathering = crate::timing::phase("tree facts");
        let facts = crate::parallel::map(&trees, TreeFacts::of);
        drop(gathering);
        let walking = crate::timing::phase("declare trees");
        let mut declarer = Declarer::new(TreeSource::Parsed(&trees, &facts));
        declarer.declare_all();
        drop(walking);
        let declared = Declared::from(declarer);
        drop(facts);
        drop(declaring);
        Self::assemble(trees, corlib_trees, references, aliases, declared, names)
    }

    /// The rest of making a compilation, once its trees are declared.
    fn assemble(
        trees: Vec<SyntaxTree>,
        corlib_trees: usize,
        references: &[&[u8]],
        aliases: &[Vec<String>],
        declared: Declared,
        names: &[&str],
    ) -> Self {
        /// Small compilations (tests, single snippets) keep their parsed trees;
        /// larger projects drop green CSTs right after declaration so metadata
        /// loading and indexing do not coexist with gigabytes of syntax nodes.
        const RETAIN_PARSED_TREES_LIMIT: usize = 64;

        // Release parsed syntax trees on large projects before loading metadata
        // references and building indexes to cut peak memory by gigabytes.
        let trees = if trees.len() > RETAIN_PARSED_TREES_LIMIT {
            let releasing = crate::timing::phase("release trees");
            let trees = Trees::unparsed_from(trees);
            drop(releasing);
            trees
        } else {
            Trees::parsed(trees)
        };
        Self::assemble_trees(trees, corlib_trees, references, aliases, declared, names)
    }

    fn assemble_trees(
        trees: Trees,
        corlib_trees: usize,
        references: &[&[u8]],
        aliases: &[Vec<String>],
        declared: Declared,
        names: &[&str],
    ) -> Self {
        let Declared {
            mut symbols,
            global,
            diagnostics: declaration_diagnostics,
            syntax_diagnostics,
            global_using_trees,
            declarations,
            anonymous: anonymous_types,
        } = declared;

        // Syntax errors first, in file order, then what the declaration pass
        // found: the order a compiler reports them in.
        let syntax_diagnostic_count = syntax_diagnostics.len();
        let mut diagnostics: Vec<_> = syntax_diagnostics
            .into_iter()
            .map(|(tree, diagnostic)| CompilationDiagnostic { tree, diagnostic })
            .collect();
        diagnostics.extend(
            declaration_diagnostics
                .into_iter()
                .map(|(tree, diagnostic)| CompilationDiagnostic { tree, diagnostic }),
        );

        // The source is declared first, so every symbol from here up came out
        // of a referenced assembly.
        let metadata_floor = symbols.len();
        let loading = crate::timing::phase("load references");
        let loaded = crate::metadata::load(&mut symbols, global, references, aliases, names);
        drop(loading);
        // A record over a referenced record could not see it while it was
        // declared: what it inherits is settled now that it can.
        let settling = crate::timing::phase("settle records");
        let declared: std::collections::HashSet<SymbolId> =
            declarations.values().copied().collect();
        crate::declare::settle_records_over_references(
            &mut symbols,
            metadata_floor,
            &declared,
            &loaded.bases,
            &trees,
        );
        drop(settling);
        let metadata_end = symbols.len();
        let declarations = Declarations::new(trees.len(), declarations);

        let indexing = crate::timing::phase("derive indexes");
        let mut compilation = Self {
            trees,
            global_using_trees,
            symbols,
            global,
            diagnostics,
            syntax_diagnostic_count,
            special_types: [None; SpecialType::ALL.len()],
            well_known: [None; WELL_KNOWN.len()],
            declarations,
            declaration_nodes: DeclaringNodes::default(),
            anonymous_types,
            corlib_trees,
            loaded,
            metadata_floor,
            metadata_end,
            base_types: SymbolCache::new(metadata_floor),
            resolving: Mutex::new(HashSet::new()),
            extensions: HashMap::new(),
            extension_members: HashMap::new(),
            conversions: RwLock::new(HashMap::new()),
            constants: RwLock::new(HashMap::new()),
            circular_constants: RwLock::new(std::collections::BTreeSet::new()),
            imports: RwLock::new(HashMap::new()),
            global_imports: RwLock::new(None),
            obsolete: std::sync::OnceLock::new(),
            metadata_names: RwLock::new(HashMap::new()),
            inheritance: RwLock::new(HashMap::new()),
            all_bases: RwLock::new(HashMap::new()),
            extended_types: RwLock::new(HashMap::new()),
            implicit_conversions: RwLock::new(HashMap::new()),
            symbol_types: SymbolCache::new(metadata_floor),
            anonymous_delegates: Mutex::new(crate::delegates::AnonymousDelegates::default()),
            options: CompilationOptions::default(),
            priorities: std::sync::OnceLock::new(),
            source_derivation: std::sync::OnceLock::new(),
            metadata_derivation: std::sync::OnceLock::new(),
            tree_assemblies: Vec::new(),
            assembly_references: Vec::new(),
            namespaces_seen: RwLock::new(HashMap::new()),
            source_friends: Vec::new(),
            metadata_references: Vec::new(),
            assembly_nullable: Vec::new(),
            tree_assemblies_also: HashMap::new(),
        };
        compilation.derive_indexes();
        drop(indexing);
        compilation
    }

    /// The symbols the source declares: those it was first declared with, and
    /// those declared since by the files edited.
    pub(crate) fn declared_symbols(&self) -> impl Iterator<Item = &crate::symbol::Symbol> + Clone {
        let all = &self.symbols.symbols;
        all.range(0..self.metadata_floor)
            .chain(all.range(self.metadata_end..all.len()))
    }

    /// The indexes worked out from the symbols and declarations rather than
    /// kept: which nodes declare each symbol, every extension method by name,
    /// and where the special types are.
    pub(crate) fn derive_indexes(&mut self) {
        self.declaration_nodes = DeclaringNodes::new(self.symbols.len(), &self.declarations);
        // The source's before those of assemblies, wherever they are numbered.
        let loaded = self.metadata_floor..self.metadata_end;
        let in_order = self
            .declared_symbols()
            .chain(self.symbols.symbols.range(loaded));
        let mut extensions: HashMap<String, Vec<SymbolId>> = HashMap::new();
        let mut members: HashMap<String, Vec<SymbolId>> = HashMap::new();
        for symbol in in_order {
            if symbol.as_method().is_some_and(|detail| detail.is_extension) {
                extensions
                    .entry(symbol.name.clone())
                    .or_default()
                    .push(symbol.id);
            }
            let extended = match &symbol.detail {
                crate::symbol::Detail::Property(detail) => detail.extended.is_some(),
                crate::symbol::Detail::Method(detail) => {
                    detail.extended.is_some() && !detail.is_extension
                }
                _ => false,
            };
            if extended {
                members
                    .entry(symbol.name.clone())
                    .or_default()
                    .push(symbol.id);
            }
        }
        self.extensions = extensions;
        self.extension_members = members;
        self.well_known = [None; WELL_KNOWN.len()];
        let well_known = WELL_KNOWN.map(|name| self.type_by_metadata_name_uncached(name));
        self.well_known = well_known;
        let mut special_types = [None; SpecialType::ALL.len()];
        for special in SpecialType::ALL {
            // `int` is the core library's `System.Int32` even where the
            // program declares a `System.Int32` of its own, as Roslyn's
            // special types always come from the core library.
            let name = special.metadata_name();
            special_types[*special as usize] = self
                .core_library_type(name)
                .or_else(|| self.type_by_metadata_name(name));
        }
        self.special_types = special_types;
    }

    /// A top-level type of the core library or a referenced assembly by its
    /// metadata name, passing over one the source declares by that name.
    fn core_library_type(&self, name: &str) -> Option<SymbolId> {
        let (namespace_path, type_name) = name.rsplit_once('.').unwrap_or(("", name));
        let mut container = self.global;
        if !namespace_path.is_empty() {
            for part in namespace_path.split('.') {
                container = self.symbols.lookup_namespace(container, part)?;
            }
        }
        let (type_name, arity) = match type_name.rsplit_once('`') {
            Some((name, arity)) => (name, arity.parse().unwrap_or(0)),
            None => (type_name, 0),
        };
        self.symbols
            .lookup(container, type_name)
            .iter()
            .copied()
            .find(|id| {
                let symbol = self.symbols.get(*id);
                symbol.kind == SymbolKind::NamedType
                    && symbol
                        .as_named_type()
                        .is_some_and(|detail| detail.arity == arity)
                    && self.is_from_corlib(*id)
            })
    }

    /// The trees, parsed as they are asked for.
    #[must_use]
    pub const fn trees(&self) -> &Trees {
        &self.trees
    }

    /// The trees the caller handed over, without the core library.
    #[must_use]
    pub fn source_trees(&self) -> Vec<SyntaxTree> {
        (self.corlib_trees..self.trees.len())
            .filter_map(|index| self.trees.get(index))
            .collect()
    }

    /// The trees that declare a `global using`.
    #[must_use]
    pub fn global_using_trees(&self) -> &[usize] {
        &self.global_using_trees
    }

    #[must_use]
    pub const fn symbols(&self) -> &Symbols {
        &self.symbols
    }

    #[must_use]
    pub const fn global_namespace(&self) -> SymbolId {
        self.global
    }

    #[must_use]
    pub fn diagnostics(&self) -> &[CompilationDiagnostic] {
        &self.diagnostics
    }

    /// Diagnostics from the user's files, leaving the core library's out.
    #[must_use]
    pub fn source_diagnostics(&self) -> Vec<&CompilationDiagnostic> {
        self.diagnostics
            .iter()
            .filter(|entry| entry.tree >= self.corlib_trees)
            .collect()
    }

    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|entry| entry.diagnostic.is_error())
    }

    /// Renders a diagnostic with the name and position of its file.
    #[must_use]
    pub fn render(&self, entry: &CompilationDiagnostic) -> String {
        entry
            .diagnostic
            .display_with(
                self.trees
                    .source(entry.tree)
                    .expect("a tree of this compilation"),
            )
            .to_string()
    }

    /// The type named by a metadata name such as
    /// `System.Collections.Generic.List\`1`.
    #[must_use]
    pub fn type_by_metadata_name(&self, name: &str) -> Option<SymbolId> {
        if let Some(index) = WELL_KNOWN.iter().position(|known| *known == name) {
            return self.well_known[index];
        }
        if let Some(found) = read(&self.metadata_names).get(name) {
            return *found;
        }
        let found = self.type_by_metadata_name_uncached(name);
        write(&self.metadata_names).insert(name.to_string(), found);
        found
    }

    fn type_by_metadata_name_uncached(&self, name: &str) -> Option<SymbolId> {
        let (namespace_path, type_name) = match name.rsplit_once('.') {
            Some((namespace, type_name)) => (namespace, type_name),
            None => ("", name),
        };

        let mut container = self.global;
        if !namespace_path.is_empty() {
            for part in namespace_path.split('.') {
                container = self.symbols.lookup_namespace(container, part)?;
            }
        }

        // `Outer+Inner` names a nested type, and each step is looked up in
        // what the step before it found.
        let mut found = None;
        for part in type_name.split('+') {
            // `List\`1` says both the name and how many type parameters.
            let (part, arity) = match part.rsplit_once('`') {
                Some((name, arity)) => (name, arity.parse().unwrap_or(0)),
                None => (part, 0),
            };
            container = self.symbols.lookup_type(container, part, arity)?;
            found = Some(container);
        }
        found
    }

    /// The type of a symbol that came out of metadata, which is worked out
    /// when its assembly is read rather than when its syntax is bound.
    #[must_use]
    pub fn metadata_type(&self, symbol: SymbolId) -> Option<&Type> {
        self.loaded.types.get(&symbol)
    }

    /// The type an extension block read from a referenced assembly extends,
    /// for the member that block declared.
    #[must_use]
    pub fn loaded_extended(&self, symbol: SymbolId) -> Option<&Type> {
        self.loaded.extended.get(&symbol)
    }

    /// The value of a `const` field read out of a referenced assembly.
    ///
    /// A literal field has no storage: `char.MaxValue` is the value, and
    /// loading it would look for a field that is not there.
    #[must_use]
    pub fn metadata_constant(&self, symbol: SymbolId) -> Option<&ConstantValue> {
        self.loaded.constants.get(&symbol)
    }

    /// What a COM attribute on a parameter read from metadata makes of it,
    /// were it an `[Optional] object` a call leaves out.
    #[must_use]
    pub fn metadata_com_default(&self, parameter: SymbolId) -> Option<crate::metadata::ComDefault> {
        self.loaded.com_defaults.get(&parameter).copied()
    }

    /// The `decimal` or `DateTime` constant a referenced assembly writes as
    /// an attribute on a field or a parameter.
    #[must_use]
    pub fn metadata_special_constant(
        &self,
        symbol: SymbolId,
    ) -> Option<crate::bound::SpecialConstant> {
        self.loaded.special_constants.get(&symbol).copied()
    }

    /// Whether a parameter read from metadata is `in` under a
    /// `modreq(InAttribute)`, rather than only marked `[In]`.
    #[must_use]
    pub fn metadata_in_modifier(&self, parameter: SymbolId) -> bool {
        self.loaded.in_modifiers.contains(&parameter)
    }

    /// The priority `[OverloadResolutionPriority(n)]` gives a member, from
    /// the source or a referenced assembly: 0 without one.
    #[must_use]
    pub fn overload_resolution_priority(&self, member: SymbolId) -> i32 {
        crate::priority::priority(self, member)
    }

    /// The `InAttribute` that the `modreq` on a metadata parameter, or on a
    /// metadata member's return, names, where that is not the framework's.
    #[must_use]
    pub fn metadata_modifier_type(&self, symbol: SymbolId) -> Option<SymbolId> {
        self.loaded.modifier_types.get(&symbol).copied()
    }

    /// The custom modifiers a metadata parameter's type, or a metadata
    /// member's return, carries in its signature.
    #[must_use]
    pub fn metadata_modifiers(
        &self,
        symbol: SymbolId,
    ) -> Option<&[crate::metadata::SignatureModifier]> {
        self.loaded.custom_modifiers.get(&symbol).map(Vec::as_slice)
    }

    /// The default value of an optional parameter read from metadata.
    #[must_use]
    pub fn metadata_parameter_default(&self, parameter: SymbolId) -> Option<&ConstantValue> {
        self.loaded.parameter_defaults.get(&parameter)
    }

    /// The struct a `fixed` buffer field read from metadata is of.
    #[must_use]
    pub fn metadata_fixed_buffer(&self, field: SymbolId) -> Option<SymbolId> {
        self.loaded.fixed_buffers.get(&field).copied()
    }

    /// The symbols a `[Conditional("...")]` in a referenced assembly names.
    #[must_use]
    pub fn metadata_conditions(&self, symbol: SymbolId) -> Option<&[String]> {
        self.loaded.conditions.get(&symbol).map(Vec::as_slice)
    }

    /// The class the language declared for `new { ... }` with these member
    /// names, in this order.
    #[must_use]
    pub fn anonymous_type(&self, names: &[String]) -> Option<SymbolId> {
        self.anonymous_types.get(names).copied()
    }

    /// The member names of an anonymous type, in order, where the class is
    /// one the language declared for `new { ... }`.
    #[must_use]
    pub fn anonymous_names(&self, symbol: SymbolId) -> Option<&[String]> {
        self.anonymous_types
            .iter()
            .find(|(_, declared)| **declared == symbol)
            .map(|(names, _)| names.as_slice())
    }

    /// What a metadata type extends and implements.
    #[must_use]
    pub fn metadata_bases(&self, symbol: SymbolId) -> Option<&[Type]> {
        self.loaded.bases.get(&symbol).map(Vec::as_slice)
    }

    /// Direct source derivation edges: each base type mapped to every source
    /// type that directly extends or implements it.
    ///
    /// Built once (in parallel, grouped by file using ephemeral trees so
    /// neither `Trees`' LRU cache nor `Compilation::imports` grows across
    /// tens of thousands of files) and persisted in snapshots.
    #[must_use]
    pub fn source_derivation_map(&self) -> &HashMap<SymbolId, Vec<SymbolId>> {
        self.source_derivation
            .get_or_init(|| self.compute_source_derivation())
    }

    /// Every source type that derives from or implements `ty` — directly when
    /// `!transitive`, or through any chain of source or metadata types when
    /// `transitive`.
    #[must_use]
    pub fn derived_source_types(&self, ty: SymbolId, transitive: bool) -> Vec<SymbolId> {
        let source_map = self.source_derivation_map();
        if !transitive {
            return source_map.get(&ty).map_or_else(Vec::new, |list| {
                list.iter().copied().filter(|&id| id != ty).collect()
            });
        }
        let meta_map = self
            .is_from_metadata(ty)
            .then(|| self.metadata_derivation_map());
        let mut found = Vec::new();
        let mut seen = HashSet::from([ty]);
        let mut queue = vec![ty];
        while let Some(current) = queue.pop() {
            if let Some(list) = source_map.get(&current) {
                for &derived in list {
                    if seen.insert(derived) {
                        found.push(derived);
                        queue.push(derived);
                    }
                }
            }
            if let Some(meta) = meta_map
                && self.is_from_metadata(current)
                && let Some(list) = meta.get(&current)
            {
                for &derived in list {
                    if seen.insert(derived) {
                        queue.push(derived);
                    }
                }
            }
        }
        found
    }

    fn metadata_derivation_map(&self) -> &HashMap<SymbolId, Vec<SymbolId>> {
        self.metadata_derivation.get_or_init(|| {
            let mut map: HashMap<SymbolId, Vec<SymbolId>> = HashMap::new();
            for (&derived, bases) in &self.loaded.bases {
                for base in bases {
                    if let Type::Named { symbol, .. } = base {
                        let list = map.entry(*symbol).or_default();
                        if !list.contains(&derived) {
                            list.push(derived);
                        }
                    }
                }
            }
            map
        })
    }

    fn compute_source_derivation(&self) -> HashMap<SymbolId, Vec<SymbolId>> {
        let timing = crate::timing::phase("derivation map");
        let equatable = self.type_by_metadata_name("System.IEquatable`1");
        let union_iface = self.type_by_metadata_name("System.Runtime.CompilerServices.IUnion");

        let mut map: HashMap<SymbolId, Vec<SymbolId>> = HashMap::new();
        let mut by_tree: HashMap<usize, Vec<(SymbolId, TextSpan)>> = HashMap::new();
        for symbol in self.declared_symbols() {
            if symbol.kind != SymbolKind::NamedType || symbol.locations.is_empty() {
                continue;
            }
            let Some(detail) = symbol.as_named_type() else {
                continue;
            };
            for reference in &detail.base_types {
                if reference.loaded_symbol().is_none() {
                    by_tree
                        .entry(reference.0.tree)
                        .or_default()
                        .push((symbol.id, reference.0.span));
                }
            }
            if matches!(
                detail.type_kind,
                Some(TypeKind::Record | TypeKind::RecordStruct)
            ) && let Some(base) = equatable
            {
                map.entry(base).or_default().push(symbol.id);
            }
            if detail.union_declaration
                && let Some(base) = union_iface
            {
                map.entry(base).or_default().push(symbol.id);
            }
        }

        let mut tree_work: Vec<(usize, Vec<(SymbolId, TextSpan)>)> = by_tree.into_iter().collect();
        tree_work.sort_unstable_by_key(|(tree, _)| *tree);

        let per_tree: Vec<Vec<(SymbolId, SymbolId)>> = if tree_work.len() > 64 {
            crate::parallel::map(&tree_work, |(tree, items)| {
                self.direct_base_edges(*tree, items)
            })
        } else {
            tree_work
                .iter()
                .map(|(tree, items)| self.direct_base_edges(*tree, items))
                .collect()
        };
        for edges in per_tree {
            for (base, derived) in edges {
                map.entry(base).or_default().push(derived);
            }
        }
        for derived in map.values_mut() {
            derived.sort_unstable_by_key(|id| id.0);
            derived.dedup();
        }
        drop(timing);
        map
    }

    /// The edges of the base types written in `tree`, read from the headers
    /// of its types where those were kept: the members have no say in them.
    fn direct_base_edges(
        &self,
        tree: usize,
        items: &[(SymbolId, TextSpan)],
    ) -> Vec<(SymbolId, SymbolId)> {
        self.trees
            .header_tree(tree)
            .filter(|syntax| {
                let root = syntax.root();
                items
                    .iter()
                    .all(|(_, span)| root.find_node(*span).is_some())
            })
            .or_else(|| self.trees.get_ephemeral(tree))
            .map_or_else(Vec::new, |syntax| {
                self.direct_base_edges_in_tree(tree, &syntax, items)
            })
    }

    /// Resolves direct base type syntax in `tree` using `syntax` ephemerally,
    /// without mutating `Trees`' LRU cache or `Compilation::imports`.
    pub(crate) fn direct_base_edges_in_tree(
        &self,
        tree: usize,
        syntax: &SyntaxTree,
        items: &[(SymbolId, TextSpan)],
    ) -> Vec<(SymbolId, SymbolId)> {
        let root = syntax.root();
        let binder = crate::binder::Binder::with_ephemeral_tree(self, tree, root.clone());
        let thread = std::thread::current().id();
        let mut edges = Vec::with_capacity(items.len());
        let mut sink = crate::binder::Diagnostics::new();
        for &(ty, span) in items {
            let Some(node) = root.find_node(span) else {
                continue;
            };
            let inserted = lock(&self.resolving).insert((thread, ty));
            let context = binder.context_at(tree, &node);
            let base = binder.resolve_type(&node, &context, &mut sink);
            if inserted {
                lock(&self.resolving).remove(&(thread, ty));
            }
            sink.clear();
            if let Type::Named { symbol, .. } = base {
                edges.push((symbol, ty));
            }
        }
        edges
    }

    /// The base types of `ty`, or `None` if they have not been worked out.
    ///
    /// The second answer says whether the caller may work them out: a type
    /// already on the stack gets an empty list rather than an infinite one.
    pub(crate) fn cached_base_types(&self, ty: SymbolId) -> Option<Vec<Type>> {
        if let Some(cached) = self.base_types.get(ty) {
            return Some(cached);
        }
        let key = (std::thread::current().id(), ty);
        if !lock(&self.resolving).insert(key) {
            return Some(Vec::new());
        }
        None
    }

    pub(crate) fn cache_base_types(&self, ty: SymbolId, resolved: Vec<Type>) {
        lock(&self.resolving).remove(&(std::thread::current().id(), ty));
        self.base_types.insert(ty, resolved);
    }

    pub(crate) fn cached_symbol_type(&self, symbol: SymbolId) -> Option<Type> {
        self.symbol_types.get(symbol)
    }

    pub(crate) fn cache_symbol_type(&self, symbol: SymbolId, ty: Type) {
        self.symbol_types.insert(symbol, ty);
    }

    pub(crate) fn cached_inheritance(&self, key: &(Type, Type)) -> Option<bool> {
        read(&self.inheritance).get(key).copied()
    }

    pub(crate) fn cache_inheritance(&self, key: (Type, Type), inherits: bool) {
        write(&self.inheritance).insert(key, inherits);
    }

    pub(crate) fn cached_all_bases(&self, ty: SymbolId) -> Option<std::sync::Arc<[Type]>> {
        read(&self.all_bases).get(&ty).cloned()
    }

    /// Keeps every base of `ty`, unless this thread is in the middle of
    /// working out some type's bases: that type answers with none until it is
    /// done, and what was collected through it is short of them.
    pub(crate) fn cache_all_bases(&self, ty: SymbolId, bases: std::sync::Arc<[Type]>) {
        if !self.resolving_here() {
            write(&self.all_bases).insert(ty, bases);
        }
    }

    pub(crate) fn cached_extended_type(&self, at: crate::symbol::Location) -> Option<Type> {
        read(&self.extended_types).get(&at).cloned()
    }

    /// Keeps the type a block extends, unless some type's bases are not
    /// known yet: a name nested in one of them would not be found.
    pub(crate) fn cache_extended_type(&self, at: crate::symbol::Location, ty: Type) {
        if !self.resolving_here() {
            write(&self.extended_types).insert(at, ty);
        }
    }

    /// Whether this thread is in the middle of working out a type's bases.
    fn resolving_here(&self) -> bool {
        let here = std::thread::current().id();
        lock(&self.resolving)
            .iter()
            .any(|(thread, _)| *thread == here)
    }

    pub(crate) fn cached_implicit(&self, key: &(Type, Type)) -> Option<bool> {
        read(&self.implicit_conversions).get(key).copied()
    }

    pub(crate) fn cache_implicit(&self, key: (Type, Type), converts: bool) {
        write(&self.implicit_conversions).insert(key, converts);
    }

    pub(crate) fn cached_conversion(&self, key: &(Type, Type)) -> Option<Option<SymbolId>> {
        read(&self.conversions).get(key).copied()
    }

    pub(crate) fn cache_conversion(&self, key: (Type, Type), operator: Option<SymbolId>) {
        write(&self.conversions).insert(key, operator);
    }

    pub(crate) fn cached_constant(&self, symbol: SymbolId) -> Option<Option<ConstantValue>> {
        read(&self.constants).get(&symbol).cloned()
    }

    pub(crate) fn cache_constant(&self, symbol: SymbolId, value: Option<ConstantValue>) {
        write(&self.constants).insert(symbol, value);
    }

    /// Notes constants whose values are written in terms of each other all
    /// the way round (CS0110): the members of one circle.
    pub(crate) fn note_circular_constants(&self, mut circle: Vec<SymbolId>) {
        circle.sort_unstable();
        circle.dedup();
        write(&self.circular_constants).insert(circle);
    }

    /// Every circle of constants found so far, each with its members in
    /// order; a circle is found when one of its members is evaluated.
    pub(crate) fn circular_constants(&self) -> Vec<Vec<SymbolId>> {
        read(&self.circular_constants).iter().cloned().collect()
    }

    pub(crate) fn cached_imports(&self, key: ImportsKey) -> Option<Vec<Import>> {
        read(&self.imports).get(&key).cloned()
    }

    pub(crate) fn cache_imports(&self, key: ImportsKey, imports: Vec<Import>) {
        write(&self.imports).insert(key, imports);
    }

    pub(crate) fn cached_global_imports(&self) -> Option<Vec<Import>> {
        read(&self.global_imports).clone()
    }

    pub(crate) fn cache_global_imports(&self, imports: Vec<Import>) {
        *write(&self.global_imports) = Some(imports);
    }

    /// The name of every extension method there is, which is where a list of
    /// what can follow a `.` starts.
    pub fn extension_method_names(&self) -> impl Iterator<Item = &str> {
        self.extensions.keys().map(String::as_str)
    }

    /// Every extension method with this name, wherever it was declared.
    #[must_use]
    pub fn extension_methods(&self, name: &str) -> &[SymbolId] {
        self.extensions.get(name).map_or(&[], Vec::as_slice)
    }

    /// The members of extension blocks called `name` that are not extension
    /// methods: properties, indexers and static methods.
    #[must_use]
    pub fn extension_members(&self, name: &str) -> &[SymbolId] {
        self.extension_members.get(name).map_or(&[], Vec::as_slice)
    }

    /// Whether a type read from metadata is `[ComImport]`, and the class its
    /// `[CoClass]` names as the attribute spells it: `Some(None)` for one
    /// with no coclass.
    #[must_use]
    pub fn metadata_com_import(&self, symbol: SymbolId) -> Option<Option<&str>> {
        self.loaded
            .com_imports
            .get(&symbol)
            .map(|co_class| co_class.as_deref())
    }

    /// What builds a `[CollectionBuilder]` type: the builder's full metadata
    /// name and the method on it that takes a `ReadOnlySpan<T>`.
    #[must_use]
    pub fn collection_builder(&self, symbol: SymbolId) -> Option<(&str, &str)> {
        self.loaded
            .builders
            .get(&symbol)
            .map(|(builder, method)| (builder.as_str(), method.as_str()))
    }

    /// The full metadata name of the builder a task-like type read from an
    /// assembly names with `[AsyncMethodBuilder(typeof(B))]`.
    #[must_use]
    pub fn metadata_async_method_builder(&self, symbol: SymbolId) -> Option<&str> {
        self.loaded.async_builders.get(&symbol).map(String::as_str)
    }

    /// The assembly a loaded type came out of.
    ///
    /// A backend needs this and the binder never does: to the binder a symbol
    /// is a symbol, and to a writer of metadata one is a row it defines and
    /// another is a row in a file it has to name.
    #[must_use]
    pub fn assembly_of(&self, symbol: SymbolId) -> Option<&Reference> {
        // A member's assembly is its type's, and a nested type's is the one
        // its enclosing type came from.
        let mut current = Some(symbol);
        while let Some(id) = current {
            if let Some(reference) = self.loaded.assemblies.get(&id) {
                return Some(reference);
            }
            current = self.symbols.get(id).container;
        }
        None
    }

    /// Another referenced assembly's type of the same namespace, name and
    /// arity as `ty`, which a name that found `ty` found as well (CS0433).
    ///
    /// A type the source declares wins over one of a reference, and the core
    /// library's loses to any other (Roslyn's `BestSymbolLocation`), so only
    /// two types of two ordinary references are ambiguous. When several
    /// assemblies are compiled together, an `internal` type exposed via
    /// `[InternalsVisibleTo]` to one assembly is still loaded for all of them,
    /// so each candidate must be both referenced by and visible to `tree`.
    #[must_use]
    pub fn same_type_elsewhere(&self, ty: SymbolId, tree: usize) -> Option<SymbolId> {
        if !self.is_from_metadata(ty) {
            return None;
        }
        let symbol = self.symbols.get(ty);
        let container = symbol.container?;
        if self.symbols.get(container).kind != SymbolKind::Namespace {
            return None;
        }
        let arity = symbol.as_named_type()?.arity;
        let corlib = self
            .special_type(SpecialType::Object)
            .and_then(|object| self.assembly_of(object))
            .map(|reference| reference.name.as_str());
        let assembly = self.assembly_of(ty)?;
        if Some(assembly.name.as_str()) == corlib {
            return None;
        }
        self.symbols
            .lookup(container, &symbol.name)
            .iter()
            .copied()
            .find(|&other| {
                other != ty
                    && self.is_from_metadata(other)
                    && self.symbols.get(other).kind == SymbolKind::NamedType
                    && self
                        .symbols
                        .get(other)
                        .as_named_type()
                        .is_some_and(|detail| detail.arity == arity)
                    && self.assembly_of(other).is_some_and(|reference| {
                        reference.name != assembly.name && Some(reference.name.as_str()) != corlib
                    })
                    && self.references_assembly_of(other, tree) != Some(false)
                    && self.sees(other, tree)
            })
    }

    /// Whether the symbol came from a referenced assembly rather than from a
    /// syntax tree.
    #[must_use]
    pub fn is_from_metadata(&self, symbol: SymbolId) -> bool {
        (self.metadata_floor..self.metadata_end).contains(&symbol.index())
    }

    /// Which assembly tree `tree` goes into, by its number in
    /// [`Compilation::set_tree_assemblies`]; `None` where nothing says.
    #[must_use]
    pub fn assembly_of_tree(&self, tree: usize) -> Option<u16> {
        self.tree_assemblies.get(tree).copied()
    }

    /// Whether `symbol` is declared in trees of two assemblies of those the
    /// compilation was made as: two projects' types of one name, which one
    /// compilation of both declares as one.
    #[must_use]
    pub fn declared_in_several_assemblies(&self, symbol: SymbolId) -> bool {
        let mut seen = None;
        for location in &self.symbols.get(symbol).locations {
            let Some(&assembly) = self.tree_assemblies.get(location.tree) else {
                continue;
            };
            if assembly == u16::MAX {
                continue;
            }
            match seen {
                None => seen = Some(assembly),
                Some(other) if other != assembly => return true,
                Some(_) => {}
            }
        }
        false
    }

    /// Which assembly `tree` goes into, as [`Compilation::set_tree_assemblies`]
    /// said: `u16::MAX` where nothing did.
    #[must_use]
    pub fn tree_assembly(&self, tree: usize) -> u16 {
        self.tree_assemblies.get(tree).copied().unwrap_or(u16::MAX)
    }

    /// Says which assembly each tree goes into, by its index into the names
    /// given to [`Compilation::create_with_references_as_any`]: a reference's
    /// internals are then seen only by the code of an assembly it names in
    /// an `[InternalsVisibleTo]`. `u16::MAX` is any of them.
    pub fn set_tree_assemblies(&mut self, assemblies: Vec<u16>) {
        if self.tree_assemblies != assemblies {
            self.tree_assemblies = assemblies;
            self.source_derivation.take();
        }
    }

    /// Says which of the assemblies the compilation was made as each one
    /// references, by index; `u16::MAX` in a list is "any of them".
    pub fn set_assembly_references(&mut self, references: Vec<Vec<u16>>) {
        if self.assembly_references != references {
            self.assembly_references = references;
            self.source_derivation.take();
        }
        if let Ok(mut seen) = self.namespaces_seen.write() {
            seen.clear();
        }
    }

    /// Whether code of assembly `from` sees what assembly `to` declares: its
    /// own, or one it references. What nothing was said about is seen.
    #[must_use]
    pub fn assembly_sees(&self, from: u16, to: u16) -> bool {
        from == to
            || from == u16::MAX
            || to == u16::MAX
            || self
                .assembly_references
                .get(usize::from(from))
                .is_none_or(|references| references.contains(&to) || references.contains(&u16::MAX))
    }

    /// The transitive reverse closure of assemblies that can reference at
    /// least one of `targets` (the target symbols' own assemblies plus every
    /// assembly that directly or transitively references them).
    ///
    /// Returns `None` when pruning would not be provably complete: no assembly
    /// reference graph, any target from metadata, any namespace (which may
    /// merge source polyfills with metadata declarations without recording
    /// metadata locations), any target synthesized late, or any target
    /// declaration with an unknown or out-of-range assembly (`u16::MAX` or
    /// `>= assembly_references.len()`).
    #[must_use]
    pub fn reachable_assemblies(&self, targets: &[SymbolId]) -> Option<HashSet<u16>> {
        if self.assembly_references.is_empty()
            || self.tree_assemblies.is_empty()
            || targets.is_empty()
        {
            return None;
        }
        let count = self.assembly_references.len();
        let mut target_assemblies: HashSet<u16> = HashSet::new();
        for &target in targets {
            if self.is_from_metadata(target)
                || target.is_late()
                || self.symbols.get(target).kind == SymbolKind::Namespace
            {
                return None;
            }
            // A synthesized member (such as an implicit default constructor)
            // has no locations of its own and lives in its container's files.
            let mut owner = target;
            let locations = loop {
                let info = self.symbols.get(owner);
                if info.kind == SymbolKind::Namespace {
                    return None;
                }
                if !info.locations.is_empty() {
                    break &info.locations;
                }
                owner = info.container?;
                if self.is_from_metadata(owner) || owner.is_late() {
                    return None;
                }
            };
            for location in locations {
                let primary = self.tree_assembly(location.tree);
                if primary == u16::MAX || usize::from(primary) >= count {
                    return None;
                }
                target_assemblies.insert(primary);
                if let Some(also) = self.tree_assemblies_also.get(&location.tree) {
                    for &extra in also {
                        if extra == u16::MAX || usize::from(extra) >= count {
                            return None;
                        }
                        target_assemblies.insert(extra);
                    }
                }
            }
        }
        if target_assemblies.is_empty() {
            return None;
        }

        let mut reverse: Vec<Vec<u16>> = vec![Vec::new(); count];
        let mut sees_all: Vec<u16> = Vec::new();
        for (from, refs) in self.assembly_references.iter().enumerate() {
            let from = u16::try_from(from).ok()?;
            for &to in refs {
                if to == u16::MAX {
                    sees_all.push(from);
                } else if let Some(list) = reverse.get_mut(usize::from(to)) {
                    list.push(from);
                }
            }
        }

        let mut reachable = target_assemblies;
        let mut queue: Vec<u16> = reachable.iter().copied().collect();
        for from in sees_all {
            if reachable.insert(from) {
                queue.push(from);
            }
        }
        while let Some(current) = queue.pop() {
            if let Some(parents) = reverse.get(usize::from(current)) {
                for &parent in parents {
                    if reachable.insert(parent) {
                        queue.push(parent);
                    }
                }
            }
        }
        Some(reachable)
    }

    /// Whether `tree` belongs to an assembly in `allowed`, or has unknown
    /// assembly ownership (`u16::MAX` or outside `assembly_references`).
    #[must_use]
    pub fn tree_in_assemblies(&self, tree: usize, allowed: &HashSet<u16>) -> bool {
        let is_allowed = |assembly: u16| {
            assembly == u16::MAX
                || usize::from(assembly) >= self.assembly_references.len()
                || allowed.contains(&assembly)
        };
        if is_allowed(self.tree_assembly(tree)) {
            return true;
        }
        self.tree_assemblies_also
            .get(&tree)
            .is_some_and(|also| also.iter().copied().any(is_allowed))
    }

    /// Whether a reference names an assembly compiled here in an
    /// `[InternalsVisibleTo]`, which is when internals of it are loaded.
    #[must_use]
    pub fn trusts_any(&self) -> bool {
        !self.loaded.trusting.is_empty()
    }

    /// Whether code in `tree` sees `symbol`, for an editor compiling several
    /// projects at once: a reference's internal type or member only where the
    /// reference names this tree's assembly in an `[InternalsVisibleTo]`, and
    /// what another project's source declares only where this tree's
    /// assembly references that project.
    #[must_use]
    pub fn sees(&self, symbol: SymbolId, tree: usize) -> bool {
        let Some(&assembly) = self.tree_assemblies.get(tree) else {
            return true;
        };
        if assembly == u16::MAX {
            return true;
        }
        self.assembly_sees_symbol(assembly, symbol)
    }

    /// Whether the assembly `symbol` was read from names the one the code
    /// in `tree` is compiled into its friend (`[InternalsVisibleTo]`).
    pub(crate) fn befriended_by(&self, symbol: SymbolId, tree: usize) -> bool {
        let Some(trusted) = self
            .assembly_of(symbol)
            .and_then(|reference| self.loaded.trusting.get(&reference.name))
        else {
            return false;
        };
        match self.tree_assemblies.get(tree) {
            Some(&assembly) if assembly != u16::MAX => trusted.contains(&assembly),
            // One assembly is being compiled, and it is the one named.
            _ => true,
        }
    }

    fn assembly_sees_symbol(&self, assembly: u16, symbol: SymbolId) -> bool {
        let internal = |id: SymbolId| {
            matches!(
                self.symbols.get(id).accessibility,
                Accessibility::Internal | Accessibility::ProtectedAndInternal
            )
        };
        if self.is_from_metadata(symbol) {
            if self.loaded.trusting.is_empty() {
                return true;
            }
            // What is in an internal type is internal, however it is marked:
            // a public extension method of an internal class.
            let mut around = Some(symbol);
            let is_internal = std::iter::from_fn(|| {
                let id = around?;
                around = self
                    .symbols
                    .get(id)
                    .container
                    .filter(|outer| self.symbols.get(*outer).kind == SymbolKind::NamedType);
                Some(id)
            })
            .any(internal);
            if !is_internal {
                return true;
            }
            return self.assembly_of(symbol).is_none_or(|reference| {
                self.loaded
                    .trusting
                    .get(&reference.name)
                    .is_none_or(|trusted| trusted.contains(&assembly))
            });
        }
        if self.assembly_references.is_empty() || symbol.is_late() {
            return true;
        }
        // A member is where its outermost type is, and internal where it or
        // a type around it is.
        let mut outermost = symbol;
        let mut is_internal = internal(symbol);
        while let Some(container) = self.symbols.get(outermost).container
            && self.symbols.get(container).kind == SymbolKind::NamedType
        {
            outermost = container;
            is_internal |= internal(outermost);
        }
        if self.symbols.get(outermost).kind != SymbolKind::NamedType {
            return true;
        }
        let declared: Vec<u16> = self
            .symbols
            .get(outermost)
            .locations
            .iter()
            .flat_map(|location| {
                std::iter::once(self.tree_assembly(location.tree)).chain(
                    self.tree_assemblies_also
                        .get(&location.tree)
                        .into_iter()
                        .flatten()
                        .copied(),
                )
            })
            .collect();
        if declared.is_empty() || declared.contains(&assembly) {
            return true;
        }
        // Another project's: one this one references, and what is internal
        // there only where that project names this one its friend.
        declared.iter().any(|&owner| {
            self.assembly_sees(assembly, owner)
                && (!is_internal
                    || owner == u16::MAX
                    || self
                        .source_friends
                        .get(usize::from(owner))
                        .is_some_and(|friends| friends.contains(&assembly)))
        })
    }

    /// Says which more assemblies than its own each tree goes into.
    pub fn set_tree_assemblies_also(&mut self, also: HashMap<usize, Vec<u16>>) {
        if self.tree_assemblies_also != also {
            self.tree_assemblies_also = also;
            self.source_derivation.take();
        }
        if let Ok(mut seen) = self.namespaces_seen.write() {
            seen.clear();
        }
    }

    /// Says which assemblies each one names in an `[assembly:
    /// InternalsVisibleTo]` of its source, by index.
    pub fn set_source_friends(&mut self, friends: Vec<Vec<u16>>) {
        if self.source_friends != friends {
            self.source_friends = friends;
            self.source_derivation.take();
        }
        if let Ok(mut seen) = self.namespaces_seen.write() {
            seen.clear();
        }
    }

    /// Says which assemblies annotate their reference types by default
    /// (`-nullable:enable`), by index; one not said of takes the
    /// compilation's own setting.
    pub fn set_assembly_nullable(&mut self, nullable: Vec<bool>) {
        self.assembly_nullable = nullable;
    }

    /// Whether reference types are annotated in file `tree` where no
    /// `#nullable` says otherwise.
    #[must_use]
    pub fn nullable_annotations_in(&self, tree: usize) -> bool {
        self.assembly_nullable
            .get(usize::from(self.tree_assembly(tree)))
            .copied()
            .unwrap_or(self.options.nullable_annotations)
    }

    /// Says which precompiled assemblies each assembly references, by
    /// lowercased file stem; an empty list says nothing. Two references
    /// that declare one type — Unity's Burst carries its own Cecil beside
    /// the one other packages use — are no ambiguity to an assembly that
    /// references only one of them.
    pub fn set_metadata_references(&mut self, references: Vec<Vec<String>>) {
        if self.metadata_references != references {
            self.metadata_references = references;
            self.source_derivation.take();
        }
        if let Ok(mut seen) = self.namespaces_seen.write() {
            seen.clear();
        }
    }

    /// Whether the code of `tree` references the assembly `symbol` came
    /// from, as far as anything says: `None` where nothing does.
    pub(crate) fn references_assembly_of(&self, symbol: SymbolId, tree: usize) -> Option<bool> {
        self.assembly_references_assembly_of(self.tree_assembly(tree), symbol)
    }

    fn assembly_references_assembly_of(&self, assembly: u16, symbol: SymbolId) -> Option<bool> {
        let names = self
            .metadata_references
            .get(usize::from(assembly))
            .filter(|names| !names.is_empty())?;
        let reference = self.assembly_of(symbol)?;
        Some(
            names
                .iter()
                .any(|name| name.eq_ignore_ascii_case(&reference.name)),
        )
    }

    /// Whether code in `tree` sees the namespace `namespace`: one with
    /// nothing in it this code sees — only another project's types, or only
    /// friends' internal ones — is not there for it, and a name there is
    /// looked up further out.
    #[must_use]
    pub fn sees_namespace(&self, namespace: SymbolId, tree: usize) -> bool {
        if self.loaded.trusting.is_empty()
            && self.assembly_references.is_empty()
            && self.metadata_references.is_empty()
        {
            return true;
        }
        let Some(&assembly) = self.tree_assemblies.get(tree) else {
            return true;
        };
        if assembly == u16::MAX {
            return true;
        }
        self.assembly_sees_namespace(assembly, namespace, 0)
    }

    fn assembly_sees_namespace(&self, assembly: u16, namespace: SymbolId, depth: usize) -> bool {
        if let Some(&known) = self
            .namespaces_seen
            .read()
            .ok()
            .and_then(|seen| seen.get(&(namespace, assembly)).copied())
            .as_ref()
        {
            return known;
        }
        let members = &self.symbols.get(namespace).members;
        let seen = members.is_empty()
            || members
                .iter()
                .any(|&member| match self.symbols.get(member).kind {
                    SymbolKind::Namespace => {
                        depth > 64 || self.assembly_sees_namespace(assembly, member, depth + 1)
                    }
                    // A namespace only a reference the assembly does not have
                    // declares is not there for it: the engine's
                    // `Unity.CompilationPipeline` does not hide
                    // `UnityEditor.Compilation.CompilationPipeline` from code in
                    // `namespace Unity.Burst` that never referenced it.
                    SymbolKind::NamedType => {
                        self.assembly_sees_symbol(assembly, member)
                            && (!self.is_from_metadata(member)
                                || self.assembly_references_assembly_of(assembly, member)
                                    != Some(false))
                    }
                    _ => true,
                });
        if let Ok(mut cache) = self.namespaces_seen.write() {
            cache.insert((namespace, assembly), seen);
        }
        seen
    }

    /// The type of `container` called `name` with `arity` type parameters
    /// that code in `tree` sees, as [`Symbols::lookup_type_from`] finds it,
    /// less a reference's internal type this tree is not a friend of.
    #[must_use]
    pub fn lookup_type_from(
        &self,
        container: SymbolId,
        name: &str,
        arity: usize,
        tree: usize,
    ) -> Option<SymbolId> {
        let mut found = None;
        for &id in self.symbols.lookup(container, name) {
            let symbol = self.symbols.get(id);
            if symbol.kind != SymbolKind::NamedType
                || symbol.as_named_type().is_none_or(|d| d.arity != arity)
                || !self.symbols.visible_from(id, tree)
                || !self.sees(id, tree)
            {
                continue;
            }
            if self.symbols.file_of(id).is_some() {
                return Some(id);
            }
            // Of two references' types, the one of the assembly the code
            // references.
            if found.is_none_or(|earlier| {
                self.references_assembly_of(earlier, tree) == Some(false)
                    && self.references_assembly_of(id, tree) == Some(true)
            }) {
                found = Some(id);
            }
        }
        found
    }

    /// The symbol behind a language keyword such as `int`.
    #[must_use]
    pub fn special_type(&self, special: SpecialType) -> Option<SymbolId> {
        self.special_types[special as usize]
    }

    /// Resolves every declared type and reports the ones that do not exist.
    ///
    /// This is the pass that turns `Foo field;` with no `Foo` anywhere into
    /// CS0246. It is separate from declaring, because a type may be used
    /// before it is declared.
    #[must_use]
    pub fn semantic_diagnostics(&self) -> Vec<CompilationDiagnostic> {
        // Bodies are bound here, as deep as they nest.
        crate::parallel::deep(|| self.semantic_diagnostics_here())
    }

    fn semantic_diagnostics_here(&self) -> Vec<CompilationDiagnostic> {
        let _whole = self.trees.keep_all();
        let mut sink = self.check_declarations(None);

        // Then the bodies, where names and expressions are bound.
        for tree in self.corlib_trees..self.trees.len() {
            sink.extend(crate::model::SemanticModel::new(self, tree).body_diagnostics());
        }

        // A type written once can be asked about many times — an alias at
        // each use, a field-like event for itself and each accessor — and
        // says the same about the access to it each time (CS0122).
        let mut told: std::collections::HashSet<(usize, u32, u32, String)> =
            std::collections::HashSet::new();
        sink.retain(|(tree, diagnostic)| {
            diagnostic.code() != rustlyn_diagnostics::ErrorCode::ErrBadAccess
                || told.insert((
                    *tree,
                    diagnostic.span().start(),
                    diagnostic.span().end(),
                    diagnostic.message().to_string(),
                ))
        });

        // What a `#pragma warning disable` switched off is not reported.
        let mut pragmas: HashMap<usize, crate::pragma::WarningState> = HashMap::new();
        sink.into_iter()
            .filter(|(tree, _)| *tree >= self.corlib_trees)
            .filter(|(tree, diagnostic)| {
                !diagnostic.can_be_suppressed()
                    || !self.options.suppressed_warnings.names(diagnostic)
                        && !pragmas
                            .entry(*tree)
                            .or_insert_with(|| {
                                self.trees
                                    .get(*tree)
                                    .map(|syntax| crate::pragma::WarningState::of(&syntax.root()))
                                    .unwrap_or_default()
                            })
                            .is_suppressed(diagnostic)
            })
            .map(|(tree, diagnostic)| CompilationDiagnostic { tree, diagnostic })
            .collect()
    }

    /// Whether the symbol comes from the synthesised core library rather than
    /// from the user's files.
    ///
    /// The two are declared by the same pass into the same table, so nothing
    /// but the file a symbol came from tells them apart — and a backend has to
    /// tell them apart, because one it defines and the other it references.
    #[must_use]
    pub fn is_from_corlib(&self, symbol: SymbolId) -> bool {
        // A symbol's locations, not its declaration nodes: a synthesised
        // member — the constructor a class gets when it declares none — has a
        // location but no node of its own, and it belongs to whichever file
        // its type does.
        self.is_from_metadata(symbol)
            || self
                .symbols
                .get(symbol)
                .locations
                .first()
                .is_some_and(|location| location.tree < self.corlib_trees)
    }

    /// The symbol a declaration node produced, which is how the semantic model
    /// gets from a piece of syntax back to what it means.
    #[must_use]
    pub fn declared_symbol(&self, tree: usize, span: TextSpan) -> Option<SymbolId> {
        self.declarations.get(tree, span)
    }

    /// Where a symbol was declared, as syntax rather than as a name.
    ///
    /// This is the way back from a symbol to its body, which is what an
    /// interpreter or a code generator needs.
    #[must_use]
    pub fn declaration_nodes(&self, symbol: SymbolId) -> &[(usize, TextSpan)] {
        self.declaration_nodes.of(symbol)
    }

    /// The syntax of a symbol's first declaration.
    #[must_use]
    pub fn declaration_node(&self, symbol: SymbolId) -> Option<rustlyn_syntax::SyntaxNode> {
        let (tree, span) = *self.declaration_nodes(symbol).first()?;
        self.trees.get(tree)?.root().find_node(span)
    }

    /// Whether a field declared in source is `ref readonly T F`: what it
    /// refers to may not be written through it.
    #[must_use]
    pub fn is_ref_readonly_field(&self, field: SymbolId) -> bool {
        self.declaration_node(field)
            .and_then(|declarator| declarator.parent().cloned())
            .and_then(|declaration| declaration.child_of_kind(rustlyn_syntax::SyntaxKind::RefType))
            .is_some_and(|reference| {
                reference
                    .child_tokens()
                    .any(|token| token.kind() == rustlyn_syntax::SyntaxKind::ReadOnlyKeyword)
            })
    }

    /// A member of an interface with what its declaration left unsaid filled
    /// in, as C# 8 reads it (Roslyn's `AdjustModifiersForAnInterfaceMember`).
    ///
    /// `void M();` is `abstract` and `void M() { }` is `virtual`, unless the
    /// member says otherwise: `sealed void M() { }` is a method nothing can
    /// override, neither sealed nor virtual, and a `private` one or a partial
    /// method is no slot of anyone's either. `abstract void I1.M();` in a
    /// derived interface takes `I1.M`'s body away again, and nothing may
    /// override that, so it is `sealed` as well. A member of any other type,
    /// or one read from metadata — whose flags already say all of this —
    /// comes back as it was declared.
    #[must_use]
    pub fn interface_member_modifiers(&self, member: SymbolId) -> Modifiers {
        use rustlyn_syntax::SyntaxKind;
        let symbol = self.symbols.get(member);
        let mut modifiers = symbol.modifiers;
        let in_interface = symbol
            .container
            .is_some_and(|owner| self.symbols.get(owner).type_kind() == Some(TypeKind::Interface));
        if !in_interface || self.is_from_metadata(member) {
            return modifiers;
        }
        let Some(node) = self.declaration_node(member) else {
            return modifiers;
        };
        if node
            .child_of_kind(SyntaxKind::ExplicitInterfaceSpecifier)
            .is_some()
        {
            if modifiers.contains(Modifiers::ABSTRACT) {
                modifiers.insert(Modifiers::SEALED);
            }
            return modifiers;
        }
        let without_sealed = Modifiers::from_bits(modifiers.bits() & !Modifiers::SEALED.bits());
        if modifiers.contains(Modifiers::STATIC) {
            return without_sealed;
        }
        let partial_method =
            symbol.kind == SymbolKind::Method && modifiers.contains(Modifiers::PARTIAL);
        if symbol.accessibility == Accessibility::Private
            || modifiers.contains(Modifiers::VIRTUAL)
            || modifiers.contains(Modifiers::ABSTRACT)
            || partial_method
        {
            return modifiers;
        }
        let with_body = |node: &rustlyn_syntax::SyntaxNode| {
            node.child_of_kind(SyntaxKind::Block).is_some()
                || node
                    .child_of_kind(SyntaxKind::ArrowExpressionClause)
                    .is_some()
        };
        // An event has a body where it wrote `add` and `remove`; a property
        // where any accessor has one, or the property is `=> e`.
        let has_body = match symbol.kind {
            SymbolKind::Event => node.kind() != SyntaxKind::VariableDeclarator,
            _ => {
                with_body(&node)
                    || node
                        .child_of_kind(SyntaxKind::AccessorList)
                        .is_some_and(|list| list.children().any(|accessor| with_body(&accessor)))
            }
        };
        if modifiers.contains(Modifiers::SEALED) {
            without_sealed
        } else if has_body
            || modifiers.contains(Modifiers::EXTERN)
            || modifiers.contains(Modifiers::PARTIAL)
        {
            modifiers.union(Modifiers::VIRTUAL)
        } else {
            modifiers.union(Modifiers::ABSTRACT)
        }
    }

    /// Every type declared anywhere, in declaration order.
    pub fn all_types(&self) -> impl Iterator<Item = &crate::symbol::Symbol> {
        self.symbols
            .iter()
            .filter(|symbol| symbol.kind == SymbolKind::NamedType)
    }
}

/// An answer per symbol, worked out once and asked for from every thread.
///
/// The symbols declared in source are numbered densely from zero, so each
/// has a slot of its own that is read without taking a lock: a lock every
/// reader takes, even a shared one, is one word every core writes to, and
/// with the questions asked millions of times that word is the bottleneck.
/// Symbols past the slots — from metadata, or made late — share a map.
#[derive(Debug)]
pub(crate) struct SymbolCache<T> {
    slots: Box<[std::sync::OnceLock<T>]>,
    rest: RwLock<HashMap<SymbolId, T>>,
}

impl<T: Clone> SymbolCache<T> {
    /// Slots for the symbols numbered below `slots`.
    pub(crate) fn new(slots: usize) -> Self {
        Self {
            slots: std::iter::repeat_with(std::sync::OnceLock::new)
                .take(slots)
                .collect(),
            rest: RwLock::new(HashMap::new()),
        }
    }

    pub(crate) fn get(&self, symbol: SymbolId) -> Option<T> {
        match self.slots.get(symbol.index()) {
            Some(slot) => slot.get().cloned(),
            None => read(&self.rest).get(&symbol).cloned(),
        }
    }

    /// Keeps an answer. Two threads that worked the same one out at once
    /// worked out the same answer, so the second is dropped.
    pub(crate) fn insert(&self, symbol: SymbolId, value: T) {
        match self.slots.get(symbol.index()) {
            Some(slot) => {
                let _ = slot.set(value);
            }
            None => {
                write(&self.rest).insert(symbol, value);
            }
        }
    }
}

/// Files waiting to be parsed, and the trees made of them so far, for
/// threads that parse and one that declares the trees in order as they come.
/// Maximum number of parsed `(SyntaxTree, TreeFacts)` held ahead of the
/// declarer during streaming compilation. Keeps syntax-tree RAM bounded to
/// tens of megabytes instead of gigabytes on large projects.
const PARSE_WINDOW: usize = 128;

enum QueueSlot {
    Pending,
    Ready(Option<(SyntaxTree, TreeFacts)>),
    Released,
}

/// Files parsed on worker threads inside a bounded sliding window ahead of the
/// declarer; each tree is taken and dropped as soon as its file is declared.
pub(crate) struct ParseQueue {
    sources: Vec<(SourceText, std::sync::Arc<ParseOptions>)>,
    next: std::sync::atomic::AtomicUsize,
    declared: std::sync::atomic::AtomicUsize,
    slots: Vec<Mutex<QueueSlot>>,
    /// What is kept of each file's tree once it is let go.
    headers: Vec<std::sync::OnceLock<Option<Headers>>>,
    gate: Mutex<()>,
    wake: std::sync::Condvar,
    /// Why the first file that failed to parse failed.
    failure: Mutex<Option<Box<dyn std::any::Any + Send>>>,
}

impl ParseQueue {
    fn new(sources: Vec<(SourceText, std::sync::Arc<ParseOptions>)>) -> Self {
        let slots = (0..sources.len())
            .map(|_| Mutex::new(QueueSlot::Pending))
            .collect();
        let headers = std::iter::repeat_with(std::sync::OnceLock::new)
            .take(sources.len())
            .collect();
        Self {
            sources,
            headers,
            next: std::sync::atomic::AtomicUsize::new(0),
            declared: std::sync::atomic::AtomicUsize::new(0),
            slots,
            gate: Mutex::new(()),
            wake: std::sync::Condvar::new(),
            failure: Mutex::new(None),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.sources.len()
    }

    pub(crate) fn source_text(&self, index: usize) -> Option<&str> {
        self.sources.get(index).map(|(source, _)| source.text())
    }

    pub(crate) fn reparse(&self, index: usize) -> Option<SyntaxTree> {
        let (source, options) = self.sources.get(index)?;
        Some(parse_with(source.clone(), options))
    }

    /// The files, each with what was kept of its tree.
    fn into_sources(
        self,
    ) -> impl Iterator<Item = (SourceText, std::sync::Arc<ParseOptions>, Option<Headers>)> {
        self.sources
            .into_iter()
            .zip(self.headers)
            .map(|((source, options), headers)| (source, options, headers.into_inner().flatten()))
    }

    fn parse_index(&self, index: usize) {
        let (source, options) = &self.sources[index];
        // A file that fails to parse still fills its slot, or the
        // declarations would wait for it for ever.
        let parsed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let tree = parse_with(source.clone(), options);
            let facts = TreeFacts::of(&tree);
            let _ = self.headers[index].set(Headers::of(&tree));
            (tree, facts)
        }));
        match parsed {
            Ok(parsed) => {
                *lock(&self.slots[index]) = QueueSlot::Ready(Some(parsed));
            }
            Err(panic) => {
                *lock(&self.slots[index]) = QueueSlot::Ready(None);
                lock(&self.failure).get_or_insert(panic);
            }
        }
        let _guard = lock(&self.gate);
        self.wake.notify_all();
    }

    /// Parses the next file nobody has taken yet, pausing when the sliding
    /// window ahead of the declarer is full; `false` when none is left.
    pub(crate) fn parse_next(&self) -> bool {
        use std::sync::atomic::Ordering;
        loop {
            let cur_next = self.next.load(Ordering::Acquire);
            if cur_next >= self.sources.len() {
                return false;
            }
            let cur_declared = self.declared.load(Ordering::Acquire);
            if cur_next < cur_declared + PARSE_WINDOW {
                if self
                    .next
                    .compare_exchange_weak(
                        cur_next,
                        cur_next + 1,
                        Ordering::AcqRel,
                        Ordering::Relaxed,
                    )
                    .is_ok()
                {
                    self.parse_index(cur_next);
                    return true;
                }
                continue;
            }
            let guard = lock(&self.gate);
            if self.next.load(Ordering::Acquire) >= self.sources.len() {
                return false;
            }
            if self.next.load(Ordering::Acquire)
                >= self.declared.load(Ordering::Acquire) + PARSE_WINDOW
            {
                drop(self.wake.wait(guard));
            }
        }
    }

    /// Takes one file's parsed tree and facts once ready, helping parse while
    /// the window has room so the declarer never waits idly on unclaimed work.
    pub(crate) fn take(&self, index: usize) -> Option<(SyntaxTree, TreeFacts)> {
        use std::sync::atomic::Ordering;
        let slot = self.slots.get(index)?;
        loop {
            {
                let mut entry = lock(slot);
                if let QueueSlot::Ready(parsed) =
                    std::mem::replace(&mut *entry, QueueSlot::Released)
                {
                    return parsed;
                }
                *entry = QueueSlot::Pending;
            }
            let cur_next = self.next.load(Ordering::Acquire);
            if cur_next <= index && cur_next < self.sources.len() {
                if self
                    .next
                    .compare_exchange_weak(
                        cur_next,
                        cur_next + 1,
                        Ordering::AcqRel,
                        Ordering::Relaxed,
                    )
                    .is_ok()
                {
                    self.parse_index(cur_next);
                }
                continue;
            }
            let guard = lock(&self.gate);
            let ready = matches!(*lock(slot), QueueSlot::Ready(_));
            if !ready {
                drop(self.wake.wait(guard));
            }
        }
    }

    /// Advances the sliding window after tree `index` has been dropped.
    pub(crate) fn mark_declared(&self, next_declared: usize) {
        self.declared
            .store(next_declared, std::sync::atomic::Ordering::Release);
        let _guard = lock(&self.gate);
        self.wake.notify_all();
    }

    /// Terminates any workers waiting on the sliding window.
    fn cancel(&self) {
        use std::sync::atomic::Ordering;
        self.next.store(self.sources.len(), Ordering::Release);
        self.declared.store(self.sources.len(), Ordering::Release);
        let _guard = lock(&self.gate);
        self.wake.notify_all();
    }
}

/// The metadata names asked for most, most asked first: the bases every
/// type has without writing them, and what the language itself builds on.
const WELL_KNOWN: [&str; 16] = [
    "System.Object",
    "System.Nullable`1",
    "System.ValueType",
    "System.Enum",
    "System.UIntPtr",
    "System.ValueTuple`2",
    "System.MulticastDelegate",
    "System.Index",
    "System.Range",
    "System.Array",
    "System.Collections.IEnumerable",
    "System.Collections.Generic.IReadOnlyList`1",
    "System.Collections.Generic.IReadOnlyCollection`1",
    "System.Collections.Generic.IList`1",
    "System.Collections.Generic.IEnumerable`1",
    "System.Collections.Generic.ICollection`1",
];

/// The caches only ever hold finished answers, so one left behind by a thread
/// that panicked is still a good answer.
fn read<T>(lock: &RwLock<T>) -> std::sync::RwLockReadGuard<'_, T> {
    lock.read()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn write<T>(lock: &RwLock<T>) -> std::sync::RwLockWriteGuard<'_, T> {
    lock.write()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

pub(crate) fn lock<T>(lock: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    lock.lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// An editor asks one compilation questions from several threads at once.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Compilation>();
};

/// Whether a file declares a `global using`, which is every file's business.
pub(crate) fn has_global_using(tree: &SyntaxTree) -> bool {
    tree.root().children().any(|child| {
        child.kind() == rustlyn_syntax::SyntaxKind::UsingDirective
            && child
                .child_token_of_kind(rustlyn_syntax::SyntaxKind::GlobalKeyword)
                .is_some()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustlyn_syntax::parse;
    use rustlyn_text::SourceText;

    /// The trees let go of leave their headers, and those say who derives
    /// from whom as the trees do.
    #[test]
    fn derivation_is_the_same_from_headers_and_from_whole_trees() {
        let texts = [
            "global using G = N.Base;\n",
            "namespace N { public class Base { public class Nested { } int x; } interface I<T> { } }\n",
            "using A = N.Base;\nnamespace M { class C : A, N.I<int> { void F() { } class D : Nested { } } }\n",
            "using static N.Base;\nnamespace N.Deep;\nclass E : Base { int y; }\nstruct S : I<E> { }\nclass Last { int z; }\n",
            "namespace N\n{\n#if NO\nclass F : Missing { }\n#else\nclass F : G { }\n#endif\nrecord R(int X) : I<R>;\n}\n",
            "class Broken : G { void (\n",
        ];
        let sources = || {
            texts
                .iter()
                .enumerate()
                .map(|(at, text)| SourceText::new(format!("{at}.cs"), *text))
        };
        let edges = |compilation: &Compilation| {
            let name = |id: SymbolId| compilation.symbols().get(id).name.clone();
            let mut edges: Vec<(String, String)> = compilation
                .source_derivation_map()
                .iter()
                .flat_map(|(base, derived)| derived.iter().map(|id| (name(*base), name(*id))))
                .collect();
            edges.sort();
            edges
        };
        let whole = Compilation::create_with_references(sources().map(parse).collect(), &[]);
        let let_go =
            Compilation::parse_with_references(sources().collect(), &ParseOptions::default(), &[]);
        assert!((0..texts.len()).any(|tree| !let_go.trees().is_parsed(tree)));
        let expected = edges(&whole);
        assert!(expected.len() >= 8, "{expected:?}");
        assert_eq!(edges(&let_go), expected);
    }

    #[test]
    fn reachable_assemblies_returns_none_for_namespaces_and_out_of_range_owners() {
        let mut compilation = Compilation::create(vec![
            parse(SourceText::new(
                "Polyfill.cs",
                "namespace System.Runtime.CompilerServices { internal sealed class Marker { } }\n",
            )),
            parse(SourceText::new(
                "Unrelated.cs",
                "namespace Other { public class Consumer { } }\n",
            )),
        ]);
        let polyfill_tree = compilation.corlib_trees;
        let unrelated_tree = polyfill_tree + 1;

        let mut tree_assemblies = vec![u16::MAX; compilation.trees().len()];
        tree_assemblies[polyfill_tree] = 0;
        tree_assemblies[unrelated_tree] = 1;
        // Assembly 0 and Assembly 1 do not reference each other.
        compilation.assembly_references = vec![vec![], vec![]];
        compilation.tree_assemblies = tree_assemblies;
        compilation.set_tree_assemblies_also(HashMap::new());

        let global = compilation.global_namespace();
        let sys = compilation
            .symbols()
            .lookup_namespace(global, "System")
            .expect("System");
        let rt = compilation
            .symbols()
            .lookup_namespace(sys, "Runtime")
            .expect("Runtime");
        let ns = compilation
            .symbols()
            .lookup_namespace(rt, "CompilerServices")
            .expect("CompilerServices");
        assert_eq!(
            compilation.reachable_assemblies(&[ns]),
            None,
            "namespace targets can merge source polyfills with metadata assemblies"
        );

        let marker = compilation.symbols().lookup(ns, "Marker")[0];
        assert!(
            compilation.reachable_assemblies(&[marker]).is_some(),
            "regular source type in valid assembly graph can be pruned"
        );

        // Out-of-range primary assembly index must bail out to `None`.
        let mut bad_primary = vec![u16::MAX; compilation.trees().len()];
        bad_primary[polyfill_tree] = 5;
        bad_primary[unrelated_tree] = 1;
        compilation.tree_assemblies = bad_primary;
        compilation.set_tree_assemblies_also(HashMap::new());
        assert_eq!(compilation.reachable_assemblies(&[marker]), None);

        // Out-of-range extra assembly index in `tree_assemblies_also` must bail out too.
        let mut good_primary = vec![u16::MAX; compilation.trees().len()];
        good_primary[polyfill_tree] = 0;
        good_primary[unrelated_tree] = 1;
        let mut also = HashMap::new();
        also.insert(polyfill_tree, vec![2]);
        compilation.tree_assemblies = good_primary;
        compilation.set_tree_assemblies_also(also);
        assert_eq!(compilation.reachable_assemblies(&[marker]), None);
    }
}
