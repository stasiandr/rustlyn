//! The syntax trees of a compilation, parsed when first asked for.
//!
//! A small compilation built from source keeps every tree pinned in memory.
//! A large compilation (or one read back from disk) does not — the declarations
//! are already in its symbol table, and a tree is needed only when something
//! asks about the syntax of one file: a body to bind, a type written in a
//! signature to resolve, or a project-wide reference scan. Most files of a
//! large project are never asked about in a session, and even when a bulk scan
//! touches thousands of files, parsed trees live in a bounded sharded LRU cache
//! so memory stays capped instead of growing to gigabytes. Work on the whole
//! program at once is the exception (see [`Trees::keep_all`]).
//!
//! Parsing is deterministic, so a tree re-parsed after eviction is identical
//! to the tree the declarations were made from: the same text under the same
//! options gives the same spans.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use rustlyn_syntax::{LanguageVersion, ParseOptions, SyntaxTree, parse_with};
use rustlyn_text::SourceText;

use crate::headers::Headers;

/// Independent LRU shards in [`Trees`], keeping parallel scans (`references`,
/// `code_lens`, `obsolete`) free of global lock contention.
const CACHE_SHARDS: usize = 16;

/// Maximum lazy syntax trees retained per shard (`16 × 32 = 512` trees total,
/// balancing hot working-set hit rate with a bounded memory ceiling).
const TREES_PER_SHARD: usize = 32;

/// One file: its pinned tree (for small/edited compilations), or what it takes
/// to parse it on demand.
#[derive(Debug)]
struct Slot {
    pinned: Option<SyntaxTree>,
    source: SourceText,
    options: Arc<ParseOptions>,
    /// The headers of its types, where they were seen when it was parsed to
    /// be declared and the tree let go.
    headers: Option<Headers>,
}

/// One shard of the bounded LRU cache for lazy syntax trees.
///
/// Entries are kept in LRU-at-front / MRU-at-back order. With
/// [`TREES_PER_SHARD`] = 32, a linear scan fits in a few cache lines and
/// avoids per-entry hash/node allocations.
#[derive(Debug, Default)]
struct Shard {
    entries: Vec<(usize, SyntaxTree)>,
}

/// The trees of a compilation, in the order the compilation numbers them.
#[derive(Debug)]
pub struct Trees {
    slots: Vec<Slot>,
    cache: Box<[Mutex<Shard>]>,
    /// How many [`KeptTrees`] there are: none is evicted while there is one.
    keeping: AtomicUsize,
}

/// While it lives, every tree parsed is kept: see [`Trees::keep_all`].
#[must_use = "the trees are kept for as long as this lives"]
#[derive(Debug)]
pub struct KeptTrees<'a>(&'a Trees);

impl Drop for KeptTrees<'_> {
    fn drop(&mut self) {
        if self.0.keeping.fetch_sub(1, Ordering::AcqRel) > 1 {
            return;
        }
        let mut evicted = Vec::new();
        for shard in &self.0.cache {
            let mut shard = shard
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let beyond = shard.entries.len().saturating_sub(TREES_PER_SHARD);
            evicted.extend(shard.entries.drain(..beyond).map(|(_, tree)| tree));
        }
        crate::parallel::drop_all(evicted);
    }
}

impl Default for Trees {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            cache: empty_cache(),
            keeping: AtomicUsize::new(0),
        }
    }
}

fn empty_cache() -> Box<[Mutex<Shard>]> {
    (0..CACHE_SHARDS)
        .map(|_| Mutex::new(Shard::default()))
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

impl Trees {
    /// Trees parsed already, pinned in memory (used for small compilations).
    #[must_use]
    pub fn parsed(trees: Vec<SyntaxTree>) -> Self {
        let mut option_sets: HashMap<(Vec<String>, LanguageVersion), Arc<ParseOptions>> =
            HashMap::new();
        let slots = trees
            .into_iter()
            .map(|tree| {
                let source = tree.source().clone();
                let options =
                    intern_options(&mut option_sets, tree.defined(), tree.language_version());
                Slot {
                    pinned: Some(tree),
                    source,
                    options,
                    headers: None,
                }
            })
            .collect();
        Self {
            slots,
            cache: empty_cache(),
            keeping: AtomicUsize::new(0),
        }
    }

    /// Releases parsed syntax trees while keeping each file's source text and
    /// parse options so any tree can be re-parsed lazily into the bounded
    /// cache on demand.
    #[must_use]
    pub fn unparsed_from(trees: Vec<SyntaxTree>) -> Self {
        let mut option_sets: HashMap<(&[String], LanguageVersion), Arc<ParseOptions>> =
            HashMap::new();
        let headers = crate::parallel::map(&trees, Headers::of);
        let slots = trees
            .iter()
            .zip(headers)
            .map(|(tree, headers)| {
                let source = tree.source().clone();
                let defined = tree.defined();
                let version = tree.language_version();
                let options = option_sets
                    .entry((defined, version))
                    .or_insert_with(|| {
                        Arc::new(
                            ParseOptions::with_symbols(defined.iter().cloned())
                                .with_language_version(version),
                        )
                    })
                    .clone();
                Slot {
                    pinned: None,
                    source,
                    options,
                    headers,
                }
            })
            .collect();
        drop(option_sets);
        crate::parallel::drop_all(trees);
        Self {
            slots,
            cache: empty_cache(),
            keeping: AtomicUsize::new(0),
        }
    }

    /// The preprocessor symbols file `index` is parsed under.
    #[must_use]
    pub fn defined(&self, index: usize) -> &[String] {
        self.slots
            .get(index)
            .map_or(&[], |slot| slot.options.preprocessor_symbols.as_slice())
    }

    /// The C# language version file `index` is parsed under, without parsing.
    #[must_use]
    pub fn language_version(&self, index: usize) -> Option<LanguageVersion> {
        self.slots
            .get(index)
            .map(|slot| slot.options.language_version)
    }

    /// Files not parsed yet, each with the options it is to be parsed under.
    #[must_use]
    pub fn unparsed(sources: Vec<(SourceText, Arc<ParseOptions>)>) -> Self {
        Self::declared(
            sources
                .into_iter()
                .map(|(source, options)| (source, options, None)),
        )
    }

    /// Files parsed and let go: each with the options it was parsed under
    /// and the headers seen in its tree.
    pub(crate) fn declared(
        sources: impl IntoIterator<Item = (SourceText, Arc<ParseOptions>, Option<Headers>)>,
    ) -> Self {
        Self {
            slots: sources
                .into_iter()
                .map(|(source, options, headers)| Slot {
                    pinned: None,
                    source,
                    options,
                    headers,
                })
                .collect(),
            cache: empty_cache(),
            keeping: AtomicUsize::new(0),
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Keeps every tree that is parsed until what this returns is dropped,
    /// and then as many as ever.
    ///
    /// Emitting a program, or binding all of it, comes back to the same files
    /// over and over: to their signatures from every body that names them.
    /// With more files than the cache holds each visit would parse the file
    /// again, which takes several times as long as all the rest.
    pub fn keep_all(&self) -> KeptTrees<'_> {
        self.keeping.fetch_add(1, Ordering::AcqRel);
        KeptTrees(self)
    }

    fn keeps_all(&self) -> bool {
        self.keeping.load(Ordering::Acquire) > 0
    }

    /// Tree `index`, parsed into the bounded LRU cache if not already present.
    #[must_use]
    pub fn get(&self, index: usize) -> Option<SyntaxTree> {
        let slot = self.slots.get(index)?;
        if let Some(tree) = &slot.pinned {
            return Some(tree.clone());
        }
        let shard_lock = &self.cache[index % CACHE_SHARDS];
        {
            let mut shard = shard_lock
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(pos) = shard.entries.iter().position(|(key, _)| *key == index) {
                let entry = shard.entries.remove(pos);
                let tree = entry.1.clone();
                shard.entries.push(entry);
                return Some(tree);
            }
        }
        // Parse outside the shard lock so parallel threads never serialize on
        // lexing/parsing.
        let parsed = parse_with(slot.source.clone(), &slot.options);
        let evicted;
        let result = {
            let mut shard = shard_lock
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(pos) = shard.entries.iter().position(|(key, _)| *key == index) {
                let entry = shard.entries.remove(pos);
                let existing = entry.1.clone();
                shard.entries.push(entry);
                evicted = Some(parsed);
                existing
            } else {
                evicted = if shard.entries.len() >= TREES_PER_SHARD && !self.keeps_all() {
                    Some(shard.entries.remove(0).1)
                } else {
                    None
                };
                shard.entries.push((index, parsed.clone()));
                parsed
            }
        };
        // Drop any evicted (or racing duplicate) tree outside the lock.
        drop(evicted);
        Some(result)
    }

    /// Tree `index`, reusing a pinned or cached tree if present, or parsing an
    /// uncached ephemeral tree without mutating the LRU cache — unless all are
    /// being kept.
    #[must_use]
    pub fn get_ephemeral(&self, index: usize) -> Option<SyntaxTree> {
        // It will be asked for again.
        if self.keeps_all() {
            return self.get(index);
        }
        let slot = self.slots.get(index)?;
        if let Some(tree) = &slot.pinned {
            return Some(tree.clone());
        }
        let shard_lock = &self.cache[index % CACHE_SHARDS];
        {
            let shard = shard_lock
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some((_, tree)) = shard.entries.iter().find(|(key, _)| *key == index) {
                return Some(tree.clone());
            }
        }
        Some(parse_with(slot.source.clone(), &slot.options))
    }

    /// The headers of the types of file `index` as a tree without members,
    /// each node where the file's own tree has it — or that tree, where it
    /// is at hand or the headers are not known.
    #[must_use]
    pub(crate) fn header_tree(&self, index: usize) -> Option<SyntaxTree> {
        let slot = self.slots.get(index)?;
        match &slot.headers {
            Some(headers) if !self.is_parsed(index) => {
                Some(headers.tree(&slot.source, &slot.options))
            }
            _ => self.get_ephemeral(index),
        }
    }

    /// The text of file `index`, without parsing it.
    #[must_use]
    pub fn source(&self, index: usize) -> Option<&SourceText> {
        self.slots.get(index).map(|slot| &slot.source)
    }

    /// Whether tree `index` is currently parsed (pinned or in the LRU cache).
    #[must_use]
    pub fn is_parsed(&self, index: usize) -> bool {
        let Some(slot) = self.slots.get(index) else {
            return false;
        };
        if slot.pinned.is_some() {
            return true;
        }
        let shard = self.cache[index % CACHE_SHARDS]
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        shard.entries.iter().any(|(key, _)| *key == index)
    }

    /// Number of lazy trees currently resident in the bounded LRU cache.
    #[must_use]
    pub fn cached_count(&self) -> usize {
        self.cache
            .iter()
            .map(|shard| {
                shard
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .entries
                    .len()
            })
            .sum()
    }
}

/// Shares one `Arc<ParseOptions>` across all files compiled with the same
/// preprocessor symbols and language version instead of allocating a copy per
/// file.
fn intern_options(
    sets: &mut HashMap<(Vec<String>, LanguageVersion), Arc<ParseOptions>>,
    defined: &[String],
    version: LanguageVersion,
) -> Arc<ParseOptions> {
    let key = (defined.to_vec(), version);
    if let Some(existing) = sets.get(&key) {
        return existing.clone();
    }
    let options = Arc::new(
        ParseOptions::with_symbols(defined.iter().cloned()).with_language_version(version),
    );
    sets.insert(key, options.clone());
    options
}

impl Trees {
    /// The same trees with file `index` given by `tree`: the others are
    /// shared, pinned or cached as they were. On lazy compilations the
    /// replaced tree goes into the bounded cache rather than pinning forever.
    #[must_use]
    pub fn with_replaced(&self, index: usize, tree: SyntaxTree) -> Self {
        assert!(
            index < self.slots.len(),
            "tree index {index} out of bounds for {} slots",
            self.slots.len()
        );
        let was_pinned = self.slots[index].pinned.is_some();
        let slots = self
            .slots
            .iter()
            .enumerate()
            .map(|(at, slot)| {
                if at == index {
                    Slot {
                        pinned: was_pinned.then(|| tree.clone()),
                        source: tree.source().clone(),
                        options: Arc::new(
                            ParseOptions::with_symbols(tree.defined().iter().cloned())
                                .with_language_version(tree.language_version()),
                        ),
                        headers: None,
                    }
                } else {
                    Slot {
                        pinned: slot.pinned.clone(),
                        source: slot.source.clone(),
                        options: slot.options.clone(),
                        headers: slot.headers.clone(),
                    }
                }
            })
            .collect();
        let target_shard = index % CACHE_SHARDS;
        let cache = self
            .cache
            .iter()
            .enumerate()
            .map(|(shard_index, shard)| {
                let mut entries: Vec<(usize, SyntaxTree)> = shard
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .entries
                    .iter()
                    .filter(|(key, _)| *key != index)
                    .cloned()
                    .collect();
                if !was_pinned && shard_index == target_shard {
                    if entries.len() >= TREES_PER_SHARD {
                        entries.remove(0);
                    }
                    entries.push((index, tree.clone()));
                }
                Mutex::new(Shard { entries })
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Self {
            slots,
            cache,
            keeping: AtomicUsize::new(0),
        }
    }

    /// The same trees with those of `fresh` in their places, or after the
    /// others where they are past them.
    pub(crate) fn with_edited(
        &self,
        fresh: &std::collections::BTreeMap<usize, SyntaxTree>,
    ) -> Self {
        let pinned = self.slots.iter().any(|slot| slot.pinned.is_some());
        let of = |tree: &SyntaxTree| Slot {
            pinned: pinned.then(|| tree.clone()),
            source: tree.source().clone(),
            options: Arc::new(
                ParseOptions::with_symbols(tree.defined().iter().cloned())
                    .with_language_version(tree.language_version()),
            ),
            headers: None,
        };
        let mut slots: Vec<Slot> = self
            .slots
            .iter()
            .enumerate()
            .map(|(index, slot)| match fresh.get(&index) {
                Some(tree) => of(tree),
                None => Slot {
                    pinned: slot.pinned.clone(),
                    source: slot.source.clone(),
                    options: slot.options.clone(),
                    headers: slot.headers.clone(),
                },
            })
            .collect();
        slots.extend(fresh.range(self.slots.len()..).map(|(_, tree)| of(tree)));
        let trees = Self {
            slots,
            cache: empty_cache(),
            keeping: AtomicUsize::new(0),
        };
        if !pinned {
            for (index, tree) in fresh {
                let mut shard = trees.cache[index % CACHE_SHARDS]
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if shard.entries.len() < TREES_PER_SHARD {
                    shard.entries.push((*index, tree.clone()));
                }
            }
        }
        trees
    }

    /// Every tree, parsing each that is not pinned or cached.
    pub fn iter(&self) -> impl Iterator<Item = SyntaxTree> + '_ {
        (0..self.len()).filter_map(|index| self.get(index))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_unparsed_tree_is_parsed_once_and_the_same_as_parsing_it_then() {
        let text = "#if FAST\nclass A { }\n#else\nclass B { }\n#endif\n";
        let options = Arc::new(ParseOptions::with_symbols(["FAST"]));
        let trees = Trees::unparsed(vec![(SourceText::new("A.cs", text), options.clone())]);
        assert!(!trees.is_parsed(0));
        assert_eq!(trees.source(0).map(SourceText::text), Some(text));
        assert!(!trees.is_parsed(0), "reading the text parses nothing");
        let tree = trees.get(0).expect("tree 0");
        assert!(trees.is_parsed(0));
        let direct = parse_with(SourceText::new("A.cs", text), &options);
        assert_eq!(tree.root().debug_tree(), direct.root().debug_tree());
        let again = trees.get(0).expect("tree 0 again");
        assert!(tree.same_green(&again), "and parsed once");
    }

    #[test]
    fn lazy_cache_evicts_least_recently_used_trees_and_stays_bounded() {
        let options = Arc::new(ParseOptions::default());
        let total = CACHE_SHARDS * TREES_PER_SHARD * 2;
        let sources: Vec<_> = (0..total)
            .map(|index| {
                (
                    SourceText::new(format!("F{index}.cs"), format!("class C{index} {{ }}")),
                    options.clone(),
                )
            })
            .collect();
        let trees = Trees::unparsed(sources);

        for index in 0..total {
            let parsed = trees.get(index).expect("tree");
            assert!(parsed.source().text().contains(&format!("C{index}")));
        }

        assert_eq!(
            trees.cached_count(),
            CACHE_SHARDS * TREES_PER_SHARD,
            "lazy cache never exceeds shard capacity"
        );
        assert!(
            !trees.is_parsed(0),
            "earliest tree was evicted from its shard"
        );
        assert!(
            trees.is_parsed(total - 1),
            "most recently used tree remains cached"
        );

        // Ephemeral lookup must not disturb or insert into the cache.
        let ephemeral = trees.get_ephemeral(0).expect("ephemeral tree 0");
        assert!(ephemeral.source().text().contains("C0"));
        assert!(!trees.is_parsed(0), "ephemeral read does not cache");
    }

    #[test]
    fn every_tree_is_kept_while_the_whole_program_is_worked_on() {
        let count = CACHE_SHARDS * TREES_PER_SHARD + 40;
        let options = Arc::new(ParseOptions::default());
        let sources = (0..count)
            .map(|index| {
                let text = format!("class C{index} {{ }}");
                (SourceText::new("C.cs", text), options.clone())
            })
            .collect();
        let trees = Trees::unparsed(sources);
        let whole = trees.keep_all();
        let nested = trees.keep_all();
        for index in 0..count {
            let _ = trees.get(index);
        }
        assert_eq!(trees.cached_count(), count);
        drop(nested);
        assert_eq!(
            trees.cached_count(),
            count,
            "the outer one still holds them"
        );
        drop(whole);
        assert_eq!(trees.cached_count(), CACHE_SHARDS * TREES_PER_SHARD);
        assert!(trees.is_parsed(count - 1), "the last used stay");
    }

    #[test]
    #[should_panic(expected = "out of bounds")]
    fn with_replaced_panics_for_out_of_bounds_index() {
        let trees = Trees::unparsed(vec![(
            SourceText::new("A.cs", "class A { }"),
            Arc::new(ParseOptions::default()),
        )]);
        let replacement = parse_with(
            SourceText::new("B.cs", "class B { }"),
            &ParseOptions::default(),
        );
        let _ = trees.with_replaced(5, replacement);
    }
}
