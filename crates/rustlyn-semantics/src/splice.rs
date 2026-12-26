//! A compilation made from another whose files declare other things now:
//! members added or gone, files added or gone.
//!
//! [`Compilation::with_trees_replaced`] serves the edits that declare nothing
//! new. For the rest the whole program used to be declared again, which on a
//! large project is parsing tens of thousands of files because one of them
//! got a field. But a declaration belongs to its file, and to nothing else
//! except the other parts of a partial type. So the edited files, and every
//! file with another part of a type of theirs, are taken out of the symbol
//! table and declared into it again; the rest of the table, and all that was
//! read out of referenced assemblies, stays as it is.
//!
//! A symbol taken out leaves an empty record behind, since the others are
//! known by their numbers. The new ones are numbered after everything there
//! is, past the symbols from metadata.
//!
//! What a file alone does not decide is refused, and the caller declares the
//! whole program: records, whose members depend on their bases, a class with
//! a primary constructor, extension blocks, top-level statements, and a new
//! shape of `new { ... }`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Mutex, RwLock};

use rustlyn_syntax::{ParseOptions, SyntaxKind, SyntaxNode, SyntaxTree, parse_with};
use rustlyn_text::{SourceText, TextSpan};

use crate::compilation::{Compilation, CompilationDiagnostic, SymbolCache, has_global_using};
use crate::declarations::DeclaringNodes;
use crate::declare::{Declared, Declarer, EditedTrees, TreeSource};
use crate::symbol::{Detail, Local, Location, Modifiers, Symbol, SymbolId, SymbolKind, Symbols};

/// What happened to one file.
#[derive(Clone, Debug)]
pub enum FileEdit {
    /// The file at this place has this text now.
    Replaced(usize, SyntaxTree),
    /// A new file: it goes after the others.
    Added(SyntaxTree),
    /// The file at this place is gone. An empty one stays there, so that the
    /// others keep their places.
    Removed(usize),
}

/// The most files declared again: past this many, declaring all of them at
/// once is no slower.
const MOST_FILES: usize = 400;

/// How much of the table may be empty records before it is made anew, as a
/// part of what the source declares.
const MOST_EMPTY: usize = 4;

/// So many are never too many: a small program is all edited soon.
const FEW: usize = 1 << 12;

impl Compilation {
    /// This compilation with some of its files edited, added or gone, and
    /// the places of the added ones, in their order — or `None` where only
    /// declaring the whole program tells what the edit makes of it.
    ///
    /// Two things differ from the compilation declared whole: the numbers of
    /// the symbols, and the order of what a namespace holds.
    #[must_use]
    pub fn with_files_edited(&self, edits: Vec<FileEdit>) -> Option<(Self, Vec<usize>)> {
        if edits.is_empty() || edits.len() > MOST_FILES {
            return None;
        }
        let timing = crate::timing::phase("splice");
        let mut fresh: BTreeMap<usize, SyntaxTree> = BTreeMap::new();
        let mut added = Vec::new();
        for edit in edits {
            let (index, tree) = match edit {
                FileEdit::Replaced(index, tree) => (index, tree),
                FileEdit::Added(tree) => {
                    let index = self.trees.len() + added.len();
                    added.push(index);
                    (index, tree)
                }
                FileEdit::Removed(index) => {
                    let name = self.trees.source(index)?.name().to_string();
                    let empty = SourceText::new(name, "");
                    let defined = self.trees.defined(index).iter().cloned();
                    let version = self.trees.language_version(index)?;
                    let options =
                        ParseOptions::with_symbols(defined).with_language_version(version);
                    (index, parse_with(empty, &options))
                }
            };
            if index < self.corlib_trees || fresh.insert(index, tree).is_some() {
                return None;
            }
        }
        let closing = crate::timing::phase("splice: other parts");
        self.add_other_parts(&mut fresh)?;
        drop(closing);

        let old: Vec<(usize, SyntaxTree)> = {
            let places: Vec<usize> = fresh
                .keys()
                .copied()
                .filter(|index| *index < self.trees.len())
                .collect();
            let trees = crate::parallel::map(&places, |&index| self.trees.get_ephemeral(index));
            places
                .into_iter()
                .zip(trees)
                .map(|(index, tree)| Some((index, tree?)))
                .collect::<Option<_>>()?
        };
        if old.iter().any(|(_, tree)| needs_the_whole(&tree.root()))
            || fresh.values().any(|tree| needs_the_whole(&tree.root()))
        {
            return None;
        }

        let trees = EditedTrees::new(&fresh, &self.trees, self.trees.len() + added.len());
        let moved = self.anonymous_types_moved(&fresh, &trees)?;

        let cloning = crate::timing::phase("splice: clone the table");
        let mut symbols = self.symbols.clone();
        drop(cloning);
        let declaring = crate::timing::phase("splice: declare");
        let emptied = self.take_out(&mut symbols, &fresh, &moved)?;
        let before = symbols.len();
        let metadata = self.metadata_floor..self.metadata_end;
        let mut declarer = Declarer::over(
            symbols,
            self.global,
            TreeSource::Edited(&trees),
            metadata.clone(),
        );
        declarer.declare_all();
        let Declared {
            mut symbols,
            diagnostics: declared_diagnostics,
            syntax_diagnostics,
            declarations: new_declarations,
            ..
        } = Declared::from(declarer);
        drop(trees);
        prune_namespaces(&mut symbols, emptied, &metadata);
        let unordered: Vec<SymbolId> = symbols
            .iter()
            .filter(|symbol| symbol.kind == SymbolKind::Namespace)
            .filter(|symbol| {
                let places = &symbol.locations;
                !places.is_sorted_by_key(|at| (at.tree, at.span.start()))
            })
            .map(|symbol| symbol.id)
            .collect();
        for id in unordered {
            symbols
                .get_mut(id)
                .locations
                .sort_by_key(|at| (at.tree, at.span.start()));
        }
        order_by_place(&mut symbols, before, &metadata);
        if symbols.len() - self.metadata_end > FEW.max(self.metadata_floor / MOST_EMPTY) {
            return None;
        }

        drop(declaring);
        let placing = crate::timing::phase("splice: declarations");
        let edited = |tree: usize| fresh.contains_key(&tree);
        let mut of_edited: BTreeMap<usize, Vec<(TextSpan, SymbolId)>> =
            fresh.keys().map(|&tree| (tree, Vec::new())).collect();
        for ((tree, span), symbol) in new_declarations {
            of_edited.entry(tree).or_default().push((span, symbol));
        }
        let declarations = self
            .declarations
            .with_files(self.trees.len() + added.len(), of_edited.into_iter());

        drop(placing);
        // Syntax first, file by file, then what declaring found.
        let syntax = self.syntax_diagnostic_count.min(self.diagnostics.len());
        let (old_syntax, old_declared) = self.diagnostics.split_at(syntax);
        let kept = |entries: &[CompilationDiagnostic]| -> Vec<CompilationDiagnostic> {
            entries
                .iter()
                .filter(|entry| !edited(entry.tree))
                .cloned()
                .collect()
        };
        let tagged = |(tree, diagnostic)| CompilationDiagnostic { tree, diagnostic };
        let mut diagnostics = kept(old_syntax);
        diagnostics.extend(syntax_diagnostics.into_iter().map(tagged));
        diagnostics.sort_by_key(|entry| entry.tree);
        let syntax_diagnostic_count = diagnostics.len();
        diagnostics.extend(kept(old_declared));
        diagnostics.extend(declared_diagnostics.into_iter().map(tagged));

        let mut global_using_trees: Vec<usize> = self
            .global_using_trees
            .iter()
            .copied()
            .filter(|tree| !edited(*tree))
            .collect();
        global_using_trees.extend(
            fresh
                .iter()
                .filter(|(_, tree)| has_global_using(tree))
                .map(|(index, _)| *index),
        );
        global_using_trees.sort_unstable();

        let mut compilation = Self {
            trees: self.trees.with_edited(&fresh),
            global_using_trees,
            symbols,
            global: self.global,
            diagnostics,
            syntax_diagnostic_count,
            special_types: self.special_types,
            well_known: self.well_known,
            declarations,
            declaration_nodes: DeclaringNodes::default(),
            anonymous_types: self.anonymous_types.clone(),
            corlib_trees: self.corlib_trees,
            loaded: self.loaded.clone(),
            metadata_floor: self.metadata_floor,
            metadata_end: self.metadata_end,
            base_types: SymbolCache::new(self.metadata_floor),
            resolving: Mutex::new(HashSet::new()),
            extensions: HashMap::new(),
            extension_members: HashMap::new(),
            conversions: RwLock::new(HashMap::new()),
            constants: RwLock::new(HashMap::new()),
            circular_constants: RwLock::new(BTreeSet::new()),
            imports: RwLock::new(HashMap::new()),
            global_imports: RwLock::new(None),
            obsolete: std::sync::OnceLock::new(),
            metadata_names: RwLock::new(HashMap::new()),
            inheritance: RwLock::new(HashMap::new()),
            all_bases: RwLock::new(HashMap::new()),
            extended_types: RwLock::new(HashMap::new()),
            implicit_conversions: RwLock::new(HashMap::new()),
            symbol_types: SymbolCache::new(self.metadata_floor),
            anonymous_delegates: Mutex::new(crate::delegates::AnonymousDelegates::default()),
            options: self.options.clone(),
            priorities: std::sync::OnceLock::new(),
            source_derivation: std::sync::OnceLock::new(),
            metadata_derivation: std::sync::OnceLock::new(),
            assembly_references: self.assembly_references.clone(),
            namespaces_seen: RwLock::new(HashMap::new()),
            source_friends: self.source_friends.clone(),
            metadata_references: self.metadata_references.clone(),
            assembly_nullable: self.assembly_nullable.clone(),
            tree_assemblies_also: self.tree_assemblies_also.clone(),
            tree_assemblies: self.tree_assemblies.clone(),
        };
        let indexing = crate::timing::phase("splice: indexes");
        compilation.derive_indexes();
        drop(indexing);

        // What the attributes of the other files say stays said. The
        // priorities first: binding an attribute may ask for them.
        let replaced: Vec<(usize, SyntaxTree)> = fresh.into_iter().collect();
        if let Some(previous) = self.priorities.get() {
            let updated =
                previous.carried_over(&compilation, &replaced, crate::priority::PRIORITIES);
            let _ = compilation.priorities.set(updated);
        }
        if let Some(previous) = self.obsolete.get() {
            let updated = previous.carried_over(&compilation, &replaced, crate::obsolete::NOTICES);
            let _ = compilation.obsolete.set(updated);
        }
        drop(timing);
        Some((compilation, added))
    }

    /// Whether a symbol was declared by a file of the program.
    fn is_declared(&self, id: SymbolId) -> bool {
        !(self.metadata_floor..self.metadata_end).contains(&id.index())
    }

    /// Adds to `fresh` every file that has another part of a type with a
    /// part in one of its files, as they were and as they are, until there
    /// is none left: a type is taken out and declared again whole.
    fn add_other_parts(&self, fresh: &mut BTreeMap<usize, SyntaxTree>) -> Option<()> {
        let in_parts: Vec<&[Location]> = self
            .symbols
            .iter()
            .filter(|symbol| symbol.kind == SymbolKind::NamedType && symbol.locations.len() > 1)
            .filter(|symbol| self.is_declared(symbol.id))
            .map(|symbol| symbol.locations.as_slice())
            .collect();
        let mut looked_at: HashSet<usize> = HashSet::new();
        loop {
            let mut wanted: BTreeSet<usize> = BTreeSet::new();
            for locations in &in_parts {
                if locations.iter().any(|at| fresh.contains_key(&at.tree)) {
                    wanted.extend(locations.iter().map(|at| at.tree));
                }
            }
            for (&index, tree) in fresh.iter() {
                if looked_at.insert(index) {
                    self.other_parts_of(&tree.root(), Some(self.global), &mut wanted);
                }
            }
            wanted.retain(|index| !fresh.contains_key(index));
            if wanted.is_empty() {
                return Some(());
            }
            if fresh.len() + wanted.len() > MOST_FILES
                || wanted.iter().any(|index| *index < self.corlib_trees)
            {
                return None;
            }
            for index in wanted {
                fresh.insert(index, self.trees.get_ephemeral(index)?);
            }
        }
    }

    /// The files that declare a type `scope` declares too, by the table as
    /// it is. `container` is what the scope is there, `None` where nothing.
    fn other_parts_of(
        &self,
        scope: &SyntaxNode,
        container: Option<SymbolId>,
        found: &mut BTreeSet<usize>,
    ) {
        let Some(container) = container else {
            return;
        };
        for child in scope.children() {
            match child.kind() {
                SyntaxKind::NamespaceDeclaration | SyntaxKind::FileScopedNamespaceDeclaration => {
                    let mut inner = Some(container);
                    for part in crate::declare::namespace_parts(&child) {
                        inner = inner.and_then(|at| self.symbols.lookup_namespace(at, &part));
                    }
                    self.other_parts_of(&child, inner, found);
                }
                kind if is_type_declaration(kind) => {
                    let Some((name, arity)) = crate::declare::type_name(&child) else {
                        continue;
                    };
                    for &id in self.symbols.lookup(container, &name) {
                        let symbol = self.symbols.get(id);
                        if symbol
                            .as_named_type()
                            .is_some_and(|detail| detail.arity == arity)
                            && self.is_declared(id)
                            && !symbol.modifiers.contains(Modifiers::FILE)
                        {
                            found.extend(symbol.locations.iter().map(|at| at.tree));
                            self.other_parts_of(&child, Some(id), found);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Where each class of a `new { ... }` that an edited file was the first
    /// to write is written now; `None` where a shape is new, or no longer
    /// written in these files.
    fn anonymous_types_moved(
        &self,
        fresh: &BTreeMap<usize, SyntaxTree>,
        trees: &EditedTrees<'_>,
    ) -> Option<HashMap<SymbolId, Location>> {
        let mut written: HashMap<Vec<String>, Location> = HashMap::new();
        for (names, location) in trees.anonymous_shapes() {
            if !self.anonymous_types.contains_key(&names) {
                return None;
            }
            written.entry(names).or_insert(location);
        }
        let mut moved = HashMap::new();
        for (names, &id) in &self.anonymous_types {
            // The class itself is nowhere; what the language gives it is at
            // the expression that was met first.
            let members = &self.symbols.get(id).members;
            let mut places = members
                .iter()
                .flat_map(|member| &self.symbols.get(*member).locations);
            if places.any(|at| fresh.contains_key(&at.tree)) {
                moved.insert(id, *written.get(names)?);
            }
        }
        Some(moved)
    }

    /// Takes what the files of `fresh` declared out of `symbols`, and gives
    /// back the namespaces left without a declaration. `None` where a
    /// symbol other than a namespace is half in these files.
    fn take_out(
        &self,
        symbols: &mut Symbols,
        fresh: &BTreeMap<usize, SyntaxTree>,
        moved: &HashMap<SymbolId, Location>,
    ) -> Option<Vec<SymbolId>> {
        let edited = |at: &Location| fresh.contains_key(&at.tree);
        // What is in an anonymous class moves with it.
        let mut moved = moved.clone();
        let mut gone = vec![false; symbols.len()];
        let mut emptied = Vec::new();
        // Whose members are gone, where the container itself stays.
        let mut left: HashMap<SymbolId, Vec<SymbolId>> = HashMap::new();
        let declared = (0..self.metadata_floor).chain(self.metadata_end..symbols.len());
        // A container is numbered before what is in it. A namespace may have
        // come out of metadata, and have been declared by a file since.
        for index in declared.chain(self.metadata_floor..self.metadata_end) {
            let symbol = &symbols.symbols[index];
            if symbol.kind == SymbolKind::Namespace {
                if symbol.locations.iter().any(edited) {
                    let symbol = &mut symbols.symbols[index];
                    symbol.locations.retain(|at| !edited(at));
                    if symbol.locations.is_empty() {
                        emptied.push(symbol.id);
                    }
                }
                continue;
            }
            if !moved.is_empty() {
                let of_container = symbol.container.and_then(|at| moved.get(&at));
                if let Some(&location) = moved.get(&symbol.id).or(of_container) {
                    moved.insert(symbol.id, location);
                    if !symbol.locations.is_empty() {
                        symbols.symbols[index].locations = vec![location];
                    }
                    continue;
                }
            }
            let inside = symbol
                .container
                .is_some_and(|container| gone[container.index()]);
            let own = symbol.locations.iter().filter(|at| edited(at)).count();
            if own > 0 && own < symbol.locations.len() {
                return None;
            }
            if !inside && own == 0 {
                continue;
            }
            gone[index] = true;
            if !inside && let Some(container) = symbol.container {
                left.entry(container).or_default().push(symbol.id);
            }
        }
        for (container, members) in left {
            let names: HashSet<String> = members
                .iter()
                .map(|member| symbols.symbols[member.index()].name.clone())
                .collect();
            symbols.symbols[container.index()]
                .members
                .retain(|member| !gone[member.index()]);
            if let Some(index) = symbols.known_names_mut(container) {
                for name in names {
                    if let Some(ids) = index.get_mut(&name) {
                        ids.retain(|id| !gone[id.index()]);
                        if ids.is_empty() {
                            index.remove(&name);
                        }
                    }
                }
            }
        }
        for (index, gone) in gone.iter().enumerate() {
            if *gone {
                let id = symbols.symbols[index].id;
                symbols.index.remove(&id);
                symbols.symbols[index] = nothing(id);
            }
        }
        Some(emptied)
    }
}

/// The record a symbol taken out leaves: of nothing, in nothing.
fn nothing(id: SymbolId) -> Symbol {
    Symbol {
        id,
        kind: SymbolKind::Local,
        name: String::new(),
        container: None,
        members: Vec::new(),
        locations: Vec::new(),
        accessibility: crate::symbol::Accessibility::NotApplicable,
        modifiers: Modifiers::empty(),
        detail: Detail::Local(Local { ty: None }),
    }
}

/// Takes out the namespaces no file declares any more and nothing is in,
/// the innermost first.
fn prune_namespaces(
    symbols: &mut Symbols,
    mut emptied: Vec<SymbolId>,
    metadata: &std::ops::Range<usize>,
) {
    emptied.sort_unstable_by(|a, b| b.cmp(a));
    for id in emptied {
        let symbol = symbols.get(id);
        if symbol.locations.is_empty()
            && symbol.members.is_empty()
            && symbol.container.is_some()
            && !metadata.contains(&id.index())
        {
            symbols.detach(id);
            symbols.index.remove(&id);
            symbols.symbols[id.index()] = nothing(id);
        }
    }
}

/// Puts the types declared since `before` where a lookup in their namespace
/// expects them: what the source declares in the order it is written, and
/// what assemblies declare after it.
fn order_by_place(symbols: &mut Symbols, before: usize, metadata: &std::ops::Range<usize>) {
    let new: HashSet<(SymbolId, String)> = symbols
        .symbols
        .range(before..symbols.len())
        .filter_map(|symbol| {
            let container = symbol.container?;
            (symbols.get(container).kind == SymbolKind::Namespace)
                .then(|| (container, symbol.name.clone()))
        })
        .collect();
    for (container, name) in new {
        let mut ids = symbols.lookup(container, &name).to_vec();
        if ids.len() < 2 {
            continue;
        }
        ids.sort_by_key(|id| {
            let first = symbols.get(*id).locations.first();
            (
                metadata.contains(&id.index()),
                first.map(|at| (at.tree, at.span.start())),
            )
        });
        if let Some(index) = symbols.known_names_mut(container) {
            index.insert(name, ids);
        }
    }
}

fn is_type_declaration(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::ClassDeclaration
            | SyntaxKind::StructDeclaration
            | SyntaxKind::InterfaceDeclaration
            | SyntaxKind::EnumDeclaration
            | SyntaxKind::DelegateDeclaration
            | SyntaxKind::RecordDeclaration
            | SyntaxKind::RecordStructDeclaration
            | SyntaxKind::UnionDeclaration
    )
}

/// Whether a file declares something that takes more than the file to know.
fn needs_the_whole(scope: &SyntaxNode) -> bool {
    scope.children().any(|child| match child.kind() {
        SyntaxKind::RecordDeclaration
        | SyntaxKind::RecordStructDeclaration
        | SyntaxKind::UnionDeclaration
        | SyntaxKind::ExtensionBlockDeclaration
        | SyntaxKind::GlobalStatement => true,
        SyntaxKind::ClassDeclaration
        | SyntaxKind::StructDeclaration
        | SyntaxKind::InterfaceDeclaration => {
            child.child_of_kind(SyntaxKind::ParameterList).is_some() || needs_the_whole(&child)
        }
        SyntaxKind::NamespaceDeclaration | SyntaxKind::FileScopedNamespaceDeclaration => {
            needs_the_whole(&child)
        }
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustlyn_syntax::parse;

    fn trees(files: &[(&str, &str)]) -> Vec<SyntaxTree> {
        files
            .iter()
            .map(|(name, text)| parse(SourceText::new(*name, *text)))
            .collect()
    }

    /// Every symbol the source declares, with the numbers of others in it
    /// given as their names, in no order; the same for each declaration.
    fn described(compilation: &Compilation) -> Vec<String> {
        let symbols = compilation.symbols();
        let named = |text: &str| -> String {
            let mut out = String::new();
            let mut rest = text;
            while let Some(at) = rest.find('#') {
                out.push_str(&rest[..at]);
                rest = &rest[at + 1..];
                let end = rest
                    .find(|c: char| !c.is_ascii_digit())
                    .unwrap_or(rest.len());
                match rest[..end].parse::<u32>() {
                    Ok(id) => {
                        let id = SymbolId(id);
                        out.push_str(&format!("<{}>", symbols.qualified_name(id)));
                    }
                    Err(_) => out.push('#'),
                }
                rest = &rest[end..];
            }
            out + rest
        };
        let mut out: Vec<String> = compilation
            .declared_symbols()
            .filter(|symbol| symbol.kind != SymbolKind::Local)
            .map(|symbol| {
                let mut symbol = symbol.clone();
                if symbol.kind == SymbolKind::Namespace {
                    symbol.members.sort_by_key(|id| {
                        let member = symbols.get(*id);
                        (
                            member.metadata_name(),
                            member.locations.first().map(|l| l.tree),
                        )
                    });
                }
                let of_container = symbols.index.get(&symbol.id).map(|names| {
                    let sorted: BTreeMap<_, _> =
                        names.iter().filter(|(_, ids)| !ids.is_empty()).collect();
                    format!("{sorted:?}")
                });
                named(&format!("{symbol:?} {of_container:?}"))
            })
            .collect();
        for (place, id) in compilation.declarations.iter() {
            out.push(named(&format!("{place:?} is {id:?}")));
        }
        for symbol in compilation.declared_symbols() {
            let nodes = compilation.declaration_nodes(symbol.id);
            if !nodes.is_empty() {
                out.push(named(&format!("{:?} at {nodes:?}", symbol.id)));
            }
        }
        for (name, ids) in &compilation.extensions {
            out.push(named(&format!("extension {name}: {ids:?}")));
        }
        out.push(named(&format!("{:?}", compilation.special_types)));
        out.sort();
        out
    }

    fn problems(compilation: &Compilation) -> Vec<String> {
        let mut out: Vec<String> = compilation
            .semantic_diagnostics()
            .iter()
            .map(|entry| compilation.render(entry))
            .collect();
        out.sort();
        out
    }

    /// An assembly to refer to: its symbols come between those the source
    /// was first declared with and those declared since.
    const REFERENCE: &[u8] =
        include_bytes!("../../rustlyn-decompile/tests/fixtures/roslyn_sample.dll");

    /// `files` with the core library in source, and `references` beside it.
    fn compiled(files: Vec<SyntaxTree>, references: &[&[u8]]) -> Compilation {
        let mut all = vec![parse(SourceText::new(
            "<corlib>",
            crate::corlib::CORLIB_SOURCE,
        ))];
        all.extend(files);
        Compilation::build(all, 1, references, &[], &[])
    }

    /// Makes `after` of `before` by splicing, one step or none, and checks
    /// it against `after` declared whole, with an assembly referred to and
    /// without. The files keep their order: one that is gone is an empty one.
    fn spliced(before: &[(&str, &str)], after: &[(&str, &str)]) -> Option<()> {
        spliced_beside(before, after, &[])?;
        spliced_beside(before, after, &[REFERENCE])
    }

    fn spliced_beside(
        before: &[(&str, &str)],
        after: &[(&str, &str)],
        references: &[&[u8]],
    ) -> Option<()> {
        let old = compiled(trees(before), references);
        assert_eq!(
            old.metadata_end > old.metadata_floor,
            !references.is_empty()
        );
        let offset = old.corlib_trees;
        let new = trees(after);
        let edits: Vec<FileEdit> = new
            .iter()
            .enumerate()
            .filter_map(|(index, tree)| match before.get(index) {
                Some((_, text)) if *text == after[index].1 => None,
                Some(_) if after[index].1.is_empty() => Some(FileEdit::Removed(offset + index)),
                Some(_) => Some(FileEdit::Replaced(offset + index, tree.clone())),
                None => Some(FileEdit::Added(tree.clone())),
            })
            .collect();
        // Asked for before, to be carried over.
        let _ = crate::obsolete::declared_notices(&old);
        let _ = crate::priority::declared_priorities(&old);
        let (made, _) = old.with_files_edited(edits)?;
        let whole = compiled(new, references);
        let (one, other) = (described(&made), described(&whole));
        let without = |all: &[String], known: &[String]| -> Vec<String> {
            let known: HashSet<&String> = known.iter().collect();
            all.iter()
                .filter(|line| !known.contains(line))
                .cloned()
                .collect()
        };
        assert_eq!(without(&one, &other), without(&other, &one));
        assert_eq!(one.len(), other.len());
        assert_eq!(problems(&made), problems(&whole));
        assert_eq!(
            crate::obsolete::declared_notices(&made).symbols.len(),
            crate::obsolete::declared_notices(&whole).symbols.len()
        );
        // What was made reads back from disk as what it is.
        let read = Compilation::read_snapshot(&made.write_snapshot()).expect("a snapshot");
        assert_eq!(described(&read), one);
        assert_eq!(read.metadata_end, made.metadata_end);
        // And it can be edited on: back to how it was.
        let back: Vec<FileEdit> = trees(before)
            .into_iter()
            .enumerate()
            .map(|(index, tree)| FileEdit::Replaced(offset + index, tree))
            .collect();
        let (back, _) = made.with_files_edited(back)?;
        if before.len() == after.len() {
            assert_eq!(described(&back), described(&old));
        }
        assert_eq!(problems(&back), problems(&old));
        Some(())
    }

    const UNIT: &str = "namespace Game.Units { public partial class Unit : IUnit { public int Health; \
        public void Hit(int by) { Health -= by; void Log() { } Log(); } } public interface IUnit { } }";
    const PART: &str = "namespace Game.Units { partial class Unit { int _armor; public Unit(int armor) { _armor = armor; } } }";
    const USER: &str = "using Game.Units; namespace Game { class Match { Unit _unit = new Unit(3); \
        void Tick() { _unit.Hit(2); _unit.Heal(1); } } static class Heals { public static void Heal(this Unit unit, int by) { } } }";

    #[test]
    fn a_member_added_changed_or_gone() {
        for unit in [
            "namespace Game.Units { public partial class Unit : IUnit { public int Health; public int Mana; \
             public void Hit(int by) { Health -= by; } } public interface IUnit { } }",
            "namespace Game.Units { public partial class Unit : IUnit { public long Health; public Unit() { } \
             public int Hit(int by, int twice) => by; [System.Obsolete(\"no\")] public void Hit(int by) { } } public interface IUnit { } }",
            "namespace Game.Units { public partial class Unit : IUnit, System.IDisposable { public void Dispose() { } } \
             public interface IUnit { void Hit(int by); } }",
            "namespace Game.Units { public partial class Unit { } }",
            "namespace Game.Units { public partial class Unit : IUnit { [Missing] private Game.Units.Gone.Kind _kind; \
             public int Health; public void Hit(int by) { } } public interface IUnit { } }",
        ] {
            spliced(
                &[("Unit.cs", UNIT), ("Part.cs", PART), ("User.cs", USER)],
                &[("Unit.cs", unit), ("Part.cs", PART), ("User.cs", USER)],
            )
            .expect("spliced");
        }
    }

    #[test]
    fn a_type_that_moves_to_another_name_or_namespace() {
        for unit in [
            "namespace Game.Units { public partial class Troop { public int Health; } public interface IUnit { } }",
            "namespace Game.Army { public partial class Unit { public int Health; public void Hit(int by) { } } }",
            "namespace Game { public partial class Unit<T> { } namespace Units { enum Kind { A, B = 3 } delegate int Make(Kind kind); } }",
            "public class Unit { public class Inner { public struct Deep { } } }",
        ] {
            spliced(
                &[("Unit.cs", UNIT), ("Part.cs", PART), ("User.cs", USER)],
                &[("Unit.cs", unit), ("Part.cs", PART), ("User.cs", USER)],
            )
            .expect("spliced");
        }
    }

    #[test]
    fn files_added_and_gone() {
        let new = "namespace Game.New { [System.Obsolete] class Fresh { } } namespace Game.Units { partial class Unit { public void Heal(int by) { } } }";
        spliced(
            &[("Unit.cs", UNIT), ("Part.cs", PART), ("User.cs", USER)],
            &[
                ("Unit.cs", UNIT),
                ("Part.cs", PART),
                ("User.cs", USER),
                ("New.cs", new),
            ],
        )
        .expect("a file added");
        spliced(
            &[
                ("Unit.cs", UNIT),
                ("Part.cs", PART),
                ("User.cs", USER),
                ("New.cs", new),
            ],
            &[
                ("Unit.cs", UNIT),
                ("Part.cs", ""),
                ("User.cs", USER),
                ("New.cs", ""),
            ],
        )
        .expect("files gone");
    }

    #[test]
    fn a_type_declared_twice_is_reported_again() {
        let twice = "namespace Game { class Match { } }";
        spliced(
            &[
                ("Unit.cs", UNIT),
                ("User.cs", USER),
                ("Other.cs", "class Other { }"),
            ],
            &[("Unit.cs", UNIT), ("User.cs", USER), ("Other.cs", twice)],
        )
        .expect("spliced");
        spliced(
            &[("Unit.cs", UNIT), ("User.cs", USER), ("Other.cs", twice)],
            &[
                ("Unit.cs", UNIT),
                ("User.cs", USER),
                ("Other.cs", "class Other { }"),
            ],
        )
        .expect("spliced");
    }

    #[test]
    fn an_anonymous_class_stays_where_it_is_met_first() {
        let first = "class A { object F() => new { X = 1, Y = 2 }; }";
        let moved = "class A { int _z; object F() => new { X = 1, Y = 2 }; }";
        let second = "class B { object G() => new { X = 3, Y = 4 }; }";
        spliced(
            &[("A.cs", first), ("B.cs", second)],
            &[("A.cs", moved), ("B.cs", second)],
        )
        .expect("the same shapes");
        let other = "class A { int _z; object F() => new { X = 1, Z = 2 }; }";
        assert!(
            spliced(
                &[("A.cs", first), ("B.cs", second)],
                &[("A.cs", other), ("B.cs", second)]
            )
            .is_none(),
            "a shape nobody declared"
        );
    }

    #[test]
    fn what_takes_the_whole_program_is_refused() {
        for text in [
            "record R(int X);",
            "class C(int x) { int F() => x; }",
            "System.Console.WriteLine();",
        ] {
            assert!(
                spliced(&[("A.cs", "class A { }")], &[("A.cs", text)]).is_none(),
                "{text}"
            );
        }
    }

    #[test]
    fn global_usings_and_constants_of_other_files_follow() {
        spliced(
            &[
                ("U.cs", "global using Game.Units;"),
                ("Unit.cs", UNIT),
                (
                    "K.cs",
                    "static class K { public const string Why = \"a\"; }",
                ),
                (
                    "C.cs",
                    "class C { [System.Obsolete(K.Why)] public Unit U; void F() { var x = U; } }",
                ),
            ],
            &[
                ("U.cs", "global using System;"),
                ("Unit.cs", UNIT),
                (
                    "K.cs",
                    "static class K { public static int N; public const string Why = \"b\"; }",
                ),
                (
                    "C.cs",
                    "class C { [System.Obsolete(K.Why)] public Unit U; void F() { var x = U; } }",
                ),
            ],
        )
        .expect("spliced");
    }
}
