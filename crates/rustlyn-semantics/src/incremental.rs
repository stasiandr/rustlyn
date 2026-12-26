//! A compilation made from another with one file edited, without declaring
//! the whole program again.
//!
//! Declaring every file of a large project — the walk over all its trees,
//! then loading its references — takes a second or more, and most edits
//! change no declaration at all: they are inside a method's body. Such an
//! edit leaves the symbol table as it was but for where things are in the
//! edited file, since what comes after the edit has moved.
//!
//! So the edited file is declared on its own, before and after the edit, and
//! the two tables compared with every place in the old one moved to where
//! the same tokens are in the new one. Where they agree, the new compilation
//! is the old one with that file's places moved, and nothing else declared
//! again; where they do not, the caller builds the whole compilation.

use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, RwLock};

use rustlyn_syntax::{SyntaxKind, SyntaxTree};
use rustlyn_text::TextSpan;

use crate::compilation::{Compilation, CompilationDiagnostic, SymbolCache, has_global_using};
use crate::declarations::DeclaringNodes;
use crate::declare::{Declared, Declarer, TreeFacts, TreeSource};
use crate::symbol::{Location, SymbolId};

/// Where each token of a file went in its edited text.
struct Moves {
    /// Each old token by where it starts, and by where it ends.
    by_start: HashMap<u32, usize>,
    by_end: HashMap<u32, usize>,
    /// The new token each old one is, where it is still there.
    to: Vec<Option<usize>>,
    new_spans: Vec<TextSpan>,
}

impl Moves {
    /// The tokens of `old` matched to those of `new` — the longest run of
    /// them that both have in order — or `None` where the edit is too large
    /// to match cheaply.
    fn between(old: &SyntaxTree, new: &SyntaxTree) -> Option<Self> {
        let (old_spans, old_keys) = tokens(old);
        let (new_spans, new_keys) = tokens(new);
        let mut to = vec![None; old_keys.len()];
        let prefix = old_keys
            .iter()
            .zip(&new_keys)
            .take_while(|(a, b)| a == b)
            .count();
        let suffix = old_keys[prefix..]
            .iter()
            .rev()
            .zip(new_keys[prefix..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        for (at, slot) in to.iter_mut().enumerate().take(prefix) {
            *slot = Some(at);
        }
        for back in 0..suffix {
            to[old_keys.len() - 1 - back] = Some(new_keys.len() - 1 - back);
        }
        let old_middle = &old_keys[prefix..old_keys.len() - suffix];
        let new_middle = &new_keys[prefix..new_keys.len() - suffix];
        if !old_middle.is_empty() && !new_middle.is_empty() {
            // The longest common subsequence of what is left, by a table
            // only as large as the edit.
            if old_middle.len().saturating_mul(new_middle.len()) > 4_000_000 {
                return None;
            }
            let (rows, columns) = (old_middle.len(), new_middle.len());
            let mut table = vec![0u32; (rows + 1) * (columns + 1)];
            for row in (0..rows).rev() {
                for column in (0..columns).rev() {
                    let at = row * (columns + 1) + column;
                    table[at] = if old_middle[row] == new_middle[column] {
                        table[at + columns + 2] + 1
                    } else {
                        table[at + columns + 1].max(table[at + 1])
                    };
                }
            }
            let (mut row, mut column) = (0, 0);
            while row < rows && column < columns {
                if old_middle[row] == new_middle[column] {
                    to[prefix + row] = Some(prefix + column);
                    row += 1;
                    column += 1;
                } else if table[(row + 1) * (columns + 1) + column]
                    >= table[row * (columns + 1) + column + 1]
                {
                    row += 1;
                } else {
                    column += 1;
                }
            }
        }
        let by_start = old_spans
            .iter()
            .enumerate()
            .map(|(at, span)| (span.start(), at))
            .collect();
        let by_end = old_spans
            .iter()
            .enumerate()
            .map(|(at, span)| (span.end(), at))
            .collect();
        Some(Self {
            by_start,
            by_end,
            to,
            new_spans,
        })
    }

    /// Where an old span is now: from the token it starts at to the one it
    /// ends at, both of which must still be there.
    fn span(&self, span: TextSpan) -> Option<TextSpan> {
        let first = self.to[*self.by_start.get(&span.start())?]?;
        if span.is_empty() {
            return Some(TextSpan::new(self.new_spans[first].start(), 0));
        }
        let last = self.to[*self.by_end.get(&span.end())?]?;
        if last < first {
            return None;
        }
        let start = self.new_spans[first].start();
        Some(TextSpan::new(start, self.new_spans[last].end() - start))
    }
}

/// Each token of a tree that is in its text, with its kind and text.
fn tokens(tree: &SyntaxTree) -> (Vec<TextSpan>, Vec<(SyntaxKind, String)>) {
    tree.root()
        .descendant_tokens()
        .filter(|token| !token.is_missing() && !token.span().is_empty())
        .map(|token| (token.span(), (token.kind(), token.text().to_string())))
        .unzip()
}

/// What declaring one file alone makes of it.
fn declared_alone(tree: &SyntaxTree) -> Declared {
    let trees = [tree.clone()];
    let facts = [TreeFacts::of(tree)];
    let mut declarer = Declarer::new(TreeSource::Parsed(&trees, &facts));
    declarer.declare_all();
    Declared::from(declarer)
}

/// The places of `tree` in `symbols` moved, or `None` where one of them is
/// not where any token now is.
fn move_symbols(symbols: &mut crate::arena::Arena, tree: usize, moves: &Moves) -> Option<()> {
    let mut lost = false;
    for index in 0..symbols.len() {
        symbols[index].for_each_location(&mut |location: &mut Location| {
            if location.tree == tree {
                match moves.span(location.span) {
                    Some(span) => location.span = span,
                    None => lost = true,
                }
            }
        });
        if lost {
            return None;
        }
    }
    Some(())
}

/// Whether the edit from `old` to `new` declares nothing other than the old
/// text did, every place moved with its tokens.
fn declares_the_same(old: &SyntaxTree, new: &SyntaxTree, moves: &Moves) -> bool {
    let before = declared_alone(old);
    let after = declared_alone(new);
    let mut moved = before.symbols.symbols.clone();
    if move_symbols(&mut moved, 0, moves).is_none() {
        return false;
    }
    if format!("{moved:?}") != format!("{:?}", after.symbols.symbols) {
        return false;
    }
    let declarations: Option<HashMap<(usize, TextSpan), _>> = before
        .declarations
        .iter()
        .map(|(&(tree, span), &symbol)| Some(((tree, moves.span(span)?), symbol)))
        .collect();
    if declarations.as_ref() != Some(&after.declarations) {
        return false;
    }
    let diagnostics: Option<Vec<_>> = before
        .diagnostics
        .iter()
        .map(|(tree, diagnostic)| {
            Some((
                *tree,
                diagnostic.clone().with_span(moves.span(diagnostic.span())?),
            ))
        })
        .collect();
    diagnostics
        .is_some_and(|diagnostics| format!("{diagnostics:?}") == format!("{:?}", after.diagnostics))
        && before.anonymous.keys().collect::<HashSet<_>>()
            == after.anonymous.keys().collect::<HashSet<_>>()
}

impl Compilation {
    /// This compilation with file `index` given by `tree`, made without
    /// declaring the program again when the edit declares nothing new — an
    /// edit inside bodies — or `None` where it does, and the whole
    /// compilation has to be built.
    ///
    /// What is worked out as it is asked for (the types of symbols, the
    /// imports of a scope) starts again empty.
    #[must_use]
    pub fn with_tree_replaced(&self, index: usize, tree: SyntaxTree) -> Option<Self> {
        self.with_trees_replaced(vec![(index, tree)])
    }

    /// The same for several files at once: a file and what the generators
    /// wrote for it. Each must declare what it did before.
    ///
    /// Works on lazy and reloaded-snapshot compilations too: only the replaced
    /// files' previous trees are parsed to diff declarations, while untouched
    /// files remain unparsed.
    #[must_use]
    pub fn with_trees_replaced(&self, replaced: Vec<(usize, SyntaxTree)>) -> Option<Self> {
        if replaced.is_empty() {
            return None;
        }
        let timing = crate::timing::phase("redeclare");
        let mut moves: HashMap<usize, Moves> = HashMap::new();
        for (index, tree) in &replaced {
            let old = self.trees.get(*index)?;
            if *index < self.corlib_trees || moves.contains_key(index) {
                return None;
            }
            let moved = Moves::between(&old, tree)?;
            if !declares_the_same(&old, tree, &moved) {
                return None;
            }
            moves.insert(*index, moved);
        }
        let span_in = |tree: usize, span: TextSpan| -> Option<TextSpan> {
            match moves.get(&tree) {
                Some(moved) => moved.span(span),
                None => Some(span),
            }
        };

        let mut symbols = self.symbols.clone();
        let mut lost = false;
        let there: Vec<SymbolId> = self
            .declared_symbols()
            .filter(|symbol| symbol.points_into(|tree| moves.contains_key(&tree)))
            .map(|symbol| symbol.id)
            .collect();
        for id in there {
            symbols
                .get_mut(id)
                .for_each_location(&mut |location: &mut Location| {
                    if moves.contains_key(&location.tree) {
                        match span_in(location.tree, location.span) {
                            Some(span) => location.span = span,
                            None => lost = true,
                        }
                    }
                });
            if lost {
                return None;
            }
        }

        let mut moved = Vec::with_capacity(moves.len());
        for (&at, moves) in &moves {
            let nodes = self.declarations.files()[at]
                .iter()
                .map(|&(span, symbol)| Some((moves.span(span)?, symbol)))
                .collect::<Option<Vec<_>>>()?;
            moved.push((at, nodes));
        }
        let declarations = self
            .declarations
            .with_files(self.trees.len(), moved.into_iter());
        let declaration_nodes = DeclaringNodes::new(symbols.len(), &declarations);

        let new_trees: HashMap<usize, &SyntaxTree> = replaced
            .iter()
            .map(|(index, tree)| (*index, tree))
            .collect();
        // Syntax first, file by file, then what declaring found — as the
        // whole compilation lists them.
        let syntax = self.syntax_diagnostic_count.min(self.diagnostics.len());
        // The old syntax diagnostics of untouched files, in their places:
        // rebuilt file by file, the edited ones from their new trees.
        let mut diagnostics = Vec::with_capacity(self.diagnostics.len());
        let mut old_syntax = self.diagnostics[..syntax].iter().peekable();
        for at in 0..self.trees.len() {
            let mut own = Vec::new();
            while old_syntax.peek().is_some_and(|entry| entry.tree == at) {
                own.push(old_syntax.next().expect("peeked").clone());
            }
            match new_trees.get(&at) {
                Some(tree) => diagnostics.extend(new_syntax(tree, at)),
                None => diagnostics.extend(own),
            }
        }
        let syntax_diagnostic_count = diagnostics.len();
        for entry in self.diagnostics.iter().skip(syntax) {
            if moves.contains_key(&entry.tree) {
                let span = span_in(entry.tree, entry.diagnostic.span())?;
                diagnostics.push(CompilationDiagnostic {
                    tree: entry.tree,
                    diagnostic: entry.diagnostic.clone().with_span(span),
                });
            } else {
                diagnostics.push(entry.clone());
            }
        }

        let mut global_using_trees: Vec<usize> = self
            .global_using_trees
            .iter()
            .copied()
            .filter(|at| !moves.contains_key(at))
            .collect();
        global_using_trees.extend(
            replaced
                .iter()
                .filter(|(_, tree)| has_global_using(tree))
                .map(|(at, _)| *at),
        );
        global_using_trees.sort_unstable();

        let mut trees = None::<crate::trees::Trees>;
        for (index, tree) in &replaced {
            trees = Some(
                trees
                    .as_ref()
                    .unwrap_or(&self.trees)
                    .with_replaced(*index, tree.clone()),
            );
        }

        let compilation = Self {
            trees: trees.expect("a tree was replaced"),
            global_using_trees,
            symbols,
            global: self.global,
            diagnostics,
            syntax_diagnostic_count,
            special_types: self.special_types,
            well_known: self.well_known,
            declarations,
            declaration_nodes,
            anonymous_types: self.anonymous_types.clone(),
            corlib_trees: self.corlib_trees,
            loaded: self.loaded.clone(),
            metadata_floor: self.metadata_floor,
            metadata_end: self.metadata_end,
            base_types: SymbolCache::new(self.metadata_floor),
            resolving: Mutex::new(HashSet::new()),
            extensions: self.extensions.clone(),
            extension_members: self.extension_members.clone(),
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

        // Incrementally carry over source `[Obsolete]` and
        // `[OverloadResolutionPriority]` tables when already computed, so a
        // 1-file save never forces a full-project rescan on the next query.
        // The priorities first: binding an attribute may ask for them.
        if let Some(previous) = self.priorities.get() {
            let updated =
                previous.carried_over(&compilation, &replaced, crate::priority::PRIORITIES);
            let _ = compilation.priorities.set(updated);
        }
        if let Some(previous) = self.obsolete.get() {
            let updated = previous.carried_over(&compilation, &replaced, crate::obsolete::NOTICES);
            let _ = compilation.obsolete.set(updated);
        }

        // Incrementally carry over direct source derivation edges when no
        // `global using` file was edited, re-resolving only the types whose
        // base-type list lies in an edited file.
        let global_using_edited = self
            .global_using_trees
            .iter()
            .any(|tree| moves.contains_key(tree))
            || compilation
                .global_using_trees
                .iter()
                .any(|tree| moves.contains_key(tree));
        if !global_using_edited && let Some(previous) = self.source_derivation.get() {
            let mut affected: HashSet<crate::symbol::SymbolId> = HashSet::new();
            let mut by_tree: HashMap<usize, Vec<(crate::symbol::SymbolId, TextSpan)>> =
                HashMap::new();
            for symbol in compilation.declared_symbols() {
                if symbol.kind != crate::symbol::SymbolKind::NamedType
                    || symbol.locations.is_empty()
                {
                    continue;
                }
                let Some(detail) = symbol.as_named_type() else {
                    continue;
                };
                let touches_edited = detail.base_types.iter().any(|reference| {
                    reference.loaded_symbol().is_none() && moves.contains_key(&reference.0.tree)
                });
                if !touches_edited {
                    continue;
                }
                affected.insert(symbol.id);
                for reference in &detail.base_types {
                    if reference.loaded_symbol().is_none() {
                        by_tree
                            .entry(reference.0.tree)
                            .or_default()
                            .push((symbol.id, reference.0.span));
                    }
                }
            }
            if affected.is_empty() {
                let _ = compilation.source_derivation.set(previous.clone());
            } else {
                let mut updated = previous.clone();
                updated.retain(|_, derived| {
                    derived.retain(|id| !affected.contains(id));
                    !derived.is_empty()
                });
                let mut touched_bases = HashSet::new();
                for (tree, items) in by_tree {
                    let edges = if let Some(syntax) = new_trees.get(&tree) {
                        compilation.direct_base_edges_in_tree(tree, syntax, &items)
                    } else if let Some(syntax) = compilation.trees.get_ephemeral(tree) {
                        compilation.direct_base_edges_in_tree(tree, &syntax, &items)
                    } else {
                        Vec::new()
                    };
                    for (base, derived) in edges {
                        updated.entry(base).or_default().push(derived);
                        touched_bases.insert(base);
                    }
                }
                let equatable = compilation.type_by_metadata_name("System.IEquatable`1");
                let union_iface =
                    compilation.type_by_metadata_name("System.Runtime.CompilerServices.IUnion");
                for &ty in &affected {
                    let Some(detail) = compilation.symbols.get(ty).as_named_type() else {
                        continue;
                    };
                    if matches!(
                        detail.type_kind,
                        Some(
                            crate::symbol::TypeKind::Record | crate::symbol::TypeKind::RecordStruct
                        )
                    ) && let Some(base) = equatable
                    {
                        updated.entry(base).or_default().push(ty);
                        touched_bases.insert(base);
                    }
                    if detail.union_declaration
                        && let Some(base) = union_iface
                    {
                        updated.entry(base).or_default().push(ty);
                        touched_bases.insert(base);
                    }
                }
                for base in touched_bases {
                    if let Some(derived) = updated.get_mut(&base) {
                        derived.sort_unstable_by_key(|id| id.0);
                        derived.dedup();
                    }
                }
                let _ = compilation.source_derivation.set(updated);
            }
        }

        drop(timing);
        Some(compilation)
    }
}

impl Compilation {
    /// The first way two compilations differ in what was declared — a
    /// symbol, where something is declared, a diagnostic — or `None`: what
    /// a compilation made by [`Self::with_tree_replaced`] is checked against
    /// the whole build of the same files.
    #[doc(hidden)]
    #[must_use]
    pub fn first_declaration_difference(&self, other: &Self) -> Option<String> {
        if self.symbols.symbols.len() != other.symbols.symbols.len() {
            return Some(format!(
                "{} symbols against {}",
                self.symbols.symbols.len(),
                other.symbols.symbols.len()
            ));
        }
        for (mine, theirs) in self.symbols.iter().zip(other.symbols.iter()) {
            let (mine, theirs) = (format!("{mine:?}"), format!("{theirs:?}"));
            if mine != theirs {
                return Some(format!("symbol\n  {mine}\n  {theirs}"));
            }
        }
        if self.declarations != other.declarations {
            let missing = self
                .declarations
                .iter()
                .find(|((tree, span), value)| other.declarations.get(*tree, *span) != Some(*value));
            return Some(format!("declarations differ: {missing:?}"));
        }
        if self.declaration_nodes != other.declaration_nodes {
            return Some("declaration nodes differ".to_string());
        }
        let (mine, theirs) = (
            format!("{:?}", self.diagnostics),
            format!("{:?}", other.diagnostics),
        );
        if mine != theirs {
            let at = self
                .diagnostics
                .iter()
                .zip(&other.diagnostics)
                .position(|(a, b)| format!("{a:?}") != format!("{b:?}"));
            return Some(format!(
                "diagnostics differ ({} against {}) first at {at:?}: {:?} / {:?}",
                self.diagnostics.len(),
                other.diagnostics.len(),
                at.and_then(|at| self.diagnostics.get(at)),
                at.and_then(|at| other.diagnostics.get(at))
            ));
        }
        if self.global_using_trees != other.global_using_trees
            || self.special_types != other.special_types
            || self.well_known != other.well_known
            || self.metadata_floor != other.metadata_floor
        {
            return Some("indexes differ".to_string());
        }
        None
    }
}

fn new_syntax(tree: &SyntaxTree, index: usize) -> impl Iterator<Item = CompilationDiagnostic> + '_ {
    tree.diagnostics()
        .iter()
        .map(move |diagnostic| CompilationDiagnostic {
            tree: index,
            diagnostic: diagnostic.clone(),
        })
}

#[cfg(test)]
mod tests {
    use rustlyn_syntax::parse;
    use rustlyn_text::SourceText;

    use crate::Compilation;

    #[test]
    fn with_tree_replaced_succeeds_on_a_reloaded_unparsed_snapshot() {
        let a = parse(SourceText::new("A.cs", "class A { public int F() => 1; }"));
        let b = parse(SourceText::new(
            "B.cs",
            "class B { int G() => new A().F(); }",
        ));
        let built = Compilation::create(vec![a, b]);
        let bytes = built.write_snapshot();
        let reloaded = Compilation::read_snapshot(&bytes).expect("snapshot reads back");

        let a_index = reloaded.trees().len() - 2;
        let b_index = reloaded.trees().len() - 1;
        assert!(!reloaded.trees().is_parsed(a_index));
        assert!(!reloaded.trees().is_parsed(b_index));

        let edited_a = parse(SourceText::new("A.cs", "class A { public int F() => 42; }"));
        let updated = reloaded
            .with_tree_replaced(a_index, edited_a)
            .expect("body edit reuses reloaded snapshot without full recompile");

        assert!(updated.trees().is_parsed(a_index));
        assert!(
            !updated.trees().is_parsed(b_index),
            "untouched files remain unparsed"
        );
        assert_eq!(
            updated.trees().source(a_index).map(SourceText::text),
            Some("class A { public int F() => 42; }")
        );
        assert!(updated.semantic_diagnostics().is_empty());
    }

    #[test]
    fn with_tree_replaced_preserves_obsolete_and_priorities_without_rescanning() {
        let old = parse(SourceText::new(
            "Old.cs",
            "public class Old { [System.Obsolete(\"gone\")] public void M() { } [OverloadResolutionPriority(3)] public void P() { } }",
        ));
        let edited = parse(SourceText::new(
            "Work.cs",
            "public class Work { public int F() => 1; }",
        ));
        let built = Compilation::create(vec![old, edited]);
        let reloaded =
            Compilation::read_snapshot(&built.write_snapshot()).expect("snapshot reads back");

        let old_index = reloaded.trees().len() - 2;
        let work_index = reloaded.trees().len() - 1;
        assert!(!reloaded.trees().is_parsed(old_index));

        let next_work = parse(SourceText::new(
            "Work.cs",
            "public class Work { public int F() => 99; }",
        ));
        let updated = reloaded
            .with_tree_replaced(work_index, next_work)
            .expect("body edit succeeds");

        let old_type = updated.type_by_metadata_name("Old").expect("Old");
        let m = updated.symbols().lookup(old_type, "M")[0];
        let p = updated.symbols().lookup(old_type, "P")[0];
        assert_eq!(
            updated.obsolete_of(m),
            Some((Some("gone".to_string()), false))
        );
        assert_eq!(crate::priority::priority(&updated, p), 3);
        assert!(
            !updated.trees().is_parsed(old_index),
            "untouched Old.cs must remain unparsed after incremental save"
        );
    }

    /// An id or a priority taken from a constant follows the constant, in
    /// whatever file it is; and what a file said of itself or of its assembly
    /// goes when the file no longer says it.
    #[test]
    fn what_attributes_say_follows_the_constants_and_files_it_comes_from() {
        let file = |name: &str, text: &str| parse(SourceText::new(name, text));
        let built = Compilation::create(vec![
            file("Ids.cs", "static class Ids { public const string A = (\"ID1\"); public const int P = (3); }"),
            file(
                "Api.cs",
                "using System.Diagnostics.CodeAnalysis; public class Api { [Experimental(Ids.A)] public static void M() { } [OverloadResolutionPriority(Ids.P)] public static void P() { } }",
            ),
            file("Use.cs", "class Use { void F() { Api.M(); } }"),
            file(
                "Attributes.cs",
                "namespace System.Diagnostics.CodeAnalysis { public class ExperimentalAttribute : System.Attribute { public ExperimentalAttribute(string id) { } } }
public class OverloadResolutionPriorityAttribute : System.Attribute { public OverloadResolutionPriorityAttribute(int p) { } }",
            ),
        ]);
        let first = built.trees().len() - 4;
        let ids = |compilation: &Compilation| -> Vec<String> {
            compilation
                .semantic_diagnostics()
                .iter()
                .filter(|entry| entry.diagnostic.own_id().is_some())
                .map(|entry| entry.diagnostic.id())
                .collect()
        };
        let priority = |compilation: &Compilation| {
            let api = compilation.type_by_metadata_name("Api").expect("Api");
            let method = compilation.symbols().lookup(api, "P")[0];
            crate::priority::priority(compilation, method)
        };
        let read =
            Compilation::read_snapshot(&built.write_snapshot()).expect("the snapshot reads back");
        assert_eq!((ids(&read), priority(&read)), (vec!["ID1".to_string()], 3));

        // The constants change, and the file that names them does not.
        let changed = read
            .with_tree_replaced(
                first,
                file(
                    "Ids.cs",
                    "static class Ids { public const string A = (\"ID2\"); public const int P = (7); }",
                ),
            )
            .expect("an edit of values");
        assert_eq!(
            (ids(&changed), priority(&changed)),
            (vec!["ID2".to_string()], 7)
        );

        // The using file joins an experimental assembly, and leaves it.
        let whole = changed
            .with_tree_replaced(
                first + 2,
                file(
                    "Use.cs",
                    "[assembly: System.Diagnostics.CodeAnalysis.Experimental(\"ALL\")] class Use { void F() { Api.M(); } }",
                ),
            )
            .expect("an edit of an attribute");
        assert_eq!(ids(&whole), Vec::<String>::new());
        let again = whole
            .with_tree_replaced(
                first + 2,
                file("Use.cs", "class Use { void F() { Api.M(); } }"),
            )
            .expect("an edit of an attribute");
        assert_eq!(ids(&again), ["ID2"]);
    }

    #[test]
    fn derivation_map_survives_snapshot_and_incremental_edits_without_parsing_untouched_files() {
        let iface = parse(SourceText::new(
            "Base.cs",
            "namespace N { public interface IRoot { } public abstract class Base : IRoot { } }",
        ));
        let alias_user = parse(SourceText::new(
            "Leaf.cs",
            "using AliasBase = N.Base;\nnamespace M { public class Leaf : AliasBase { public int F() => 1; } }",
        ));
        let unrelated = parse(SourceText::new(
            "Other.cs",
            "namespace N { public class Sibling : IRoot { } }",
        ));
        let built = Compilation::create(vec![iface, alias_user, unrelated]);
        let reloaded =
            Compilation::read_snapshot(&built.write_snapshot()).expect("snapshot reads back");

        let base_idx = reloaded.trees().len() - 3;
        let leaf_idx = reloaded.trees().len() - 2;
        let other_idx = reloaded.trees().len() - 1;
        assert_eq!(reloaded.trees().cached_count(), 0);

        let iroot = reloaded.type_by_metadata_name("N.IRoot").expect("IRoot");
        let base = reloaded.type_by_metadata_name("N.Base").expect("Base");
        let leaf = reloaded.type_by_metadata_name("M.Leaf").expect("Leaf");
        let sibling = reloaded
            .type_by_metadata_name("N.Sibling")
            .expect("Sibling");

        let direct = reloaded.derived_source_types(iroot, false);
        assert!(
            direct.contains(&base) && direct.contains(&sibling),
            "{direct:?}"
        );
        assert!(!direct.contains(&leaf), "{direct:?}");

        let transitive = reloaded.derived_source_types(iroot, true);
        assert!(
            transitive.contains(&base)
                && transitive.contains(&sibling)
                && transitive.contains(&leaf),
            "{transitive:?}"
        );
        // Querying derived types after snapshot reload must not parse any file.
        assert_eq!(reloaded.trees().cached_count(), 0);
        assert!(!reloaded.trees().is_parsed(base_idx));
        assert!(!reloaded.trees().is_parsed(leaf_idx));
        assert!(!reloaded.trees().is_parsed(other_idx));

        // Body edit on Leaf.cs carries over the derivation map without parsing Other.cs.
        let edited_leaf = parse(SourceText::new(
            "Leaf.cs",
            "using AliasBase = N.Base;\nnamespace M { public class Leaf : AliasBase { public int F() => 42; } }",
        ));
        let updated = reloaded
            .with_tree_replaced(leaf_idx, edited_leaf)
            .expect("body edit succeeds");
        let transitive_after = updated.derived_source_types(iroot, true);
        assert!(
            transitive_after.contains(&base)
                && transitive_after.contains(&sibling)
                && transitive_after.contains(&leaf),
            "{transitive_after:?}"
        );
        assert!(
            !updated.trees().is_parsed(other_idx),
            "untouched Other.cs must remain unparsed after incremental save"
        );
    }
}
