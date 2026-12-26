//! Which node declares which symbol, and back.
//!
//! Kept file by file, so that a compilation with a file or two edited shares
//! the lists of all the others with the one it was made of.

use std::collections::HashMap;
use std::sync::Arc;

use rustlyn_text::TextSpan;

use crate::symbol::SymbolId;

type OfFile = Arc<[(TextSpan, SymbolId)]>;

/// The symbol each declaring node declares, by the tree and place of the node.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Declarations {
    /// Of each file, by place.
    files: Vec<OfFile>,
}

impl Declarations {
    /// What was declared in a program of `trees` files.
    pub(crate) fn new(trees: usize, declared: HashMap<(usize, TextSpan), SymbolId>) -> Self {
        let mut files: Vec<Vec<(TextSpan, SymbolId)>> = vec![Vec::new(); trees];
        for ((tree, span), symbol) in declared {
            files[tree].push((span, symbol));
        }
        Self::of_files(files)
    }

    pub(crate) fn of_files(files: Vec<Vec<(TextSpan, SymbolId)>>) -> Self {
        let nothing: OfFile = Arc::from([]);
        let files = files
            .into_iter()
            .map(|mut nodes| {
                if nodes.is_empty() {
                    return nothing.clone();
                }
                if !nodes.is_sorted_by_key(|(span, _)| *span) {
                    nodes.sort_unstable_by_key(|(span, _)| *span);
                }
                Arc::from(nodes)
            })
            .collect();
        Self { files }
    }

    /// These, with what the files `declared` says something of declare
    /// instead; one after the last is a new file.
    pub(crate) fn with_files(
        &self,
        trees: usize,
        declared: impl Iterator<Item = (usize, Vec<(TextSpan, SymbolId)>)>,
    ) -> Self {
        let mut files = self.files.clone();
        files.resize(trees, Arc::from([]));
        for (tree, mut nodes) in declared {
            nodes.sort_unstable_by_key(|(span, _)| *span);
            files[tree] = Arc::from(nodes);
        }
        Self { files }
    }

    pub(crate) fn get(&self, tree: usize, span: TextSpan) -> Option<SymbolId> {
        let nodes = self.files.get(tree)?;
        let at = nodes.binary_search_by_key(&span, |(span, _)| *span).ok()?;
        Some(nodes[at].1)
    }

    /// The nodes of every file, by place.
    pub(crate) fn files(&self) -> &[OfFile] {
        &self.files
    }

    /// Every node with its symbol, by file and place.
    pub(crate) fn iter(&self) -> impl Iterator<Item = ((usize, TextSpan), SymbolId)> {
        self.files.iter().enumerate().flat_map(|(tree, nodes)| {
            nodes
                .iter()
                .map(move |&(span, symbol)| ((tree, span), symbol))
        })
    }
}

/// The nodes that declare each symbol, by file and place.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct DeclaringNodes {
    /// Where the nodes of each symbol start, and those of the last end.
    starts: Vec<u32>,
    nodes: Vec<(usize, TextSpan)>,
}

impl DeclaringNodes {
    /// Those of a program of `symbols` symbols.
    pub(crate) fn new(symbols: usize, declarations: &Declarations) -> Self {
        let mut starts = vec![0u32; symbols + 1];
        for (_, symbol) in declarations.iter() {
            starts[symbol.index() + 1] += 1;
        }
        let mut total = 0;
        for start in &mut starts {
            total += *start;
            *start = total;
        }
        // Met by file and place, so each symbol's are in that order too.
        let mut next = starts.clone();
        let mut nodes = vec![(0, TextSpan::new(0, 0)); total as usize];
        for (place, symbol) in declarations.iter() {
            let at = &mut next[symbol.index()];
            nodes[*at as usize] = place;
            *at += 1;
        }
        Self { starts, nodes }
    }

    pub(crate) fn of(&self, symbol: SymbolId) -> &[(usize, TextSpan)] {
        let range =
            |at: usize| Some(*self.starts.get(at)? as usize..*self.starts.get(at + 1)? as usize);
        range(symbol.index()).map_or(&[], |range| &self.nodes[range])
    }
}
