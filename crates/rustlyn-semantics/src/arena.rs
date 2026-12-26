//! Where the symbols of a compilation are kept.
//!
//! A compilation made of another one with a file or two edited has all but a
//! few of its symbols: the arena is in chunks the two share, and a chunk is
//! copied when a symbol in it is changed. Copying the whole table instead
//! takes longer than declaring the files edited, and as much memory again.

use std::ops::Range;
use std::sync::Arc;

use crate::symbol::Symbol;

/// How many symbols are in a chunk; all but the last one are full.
pub(crate) const CHUNK: usize = 1 << 10;

/// Symbols by number, in chunks shared with the arenas cloned from this one.
#[derive(Clone, Default)]
pub(crate) struct Arena {
    chunks: Vec<Arc<Vec<Symbol>>>,
}

impl Arena {
    /// An arena of chunks made apart, each [`CHUNK`] long but the last;
    /// `None` where one is not.
    pub(crate) fn of_chunks(chunks: Vec<Vec<Symbol>>) -> Option<Self> {
        let (last, full) = match chunks.split_last() {
            Some((last, full)) => (last.len(), full),
            None => return Some(Self::default()),
        };
        if last == 0 || last > CHUNK || full.iter().any(|chunk| chunk.len() != CHUNK) {
            return None;
        }
        Some(Self {
            chunks: chunks.into_iter().map(Arc::new).collect(),
        })
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.chunks
            .last()
            .map_or(0, |last| (self.chunks.len() - 1) * CHUNK + last.len())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.chunks.is_empty()
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        self.chunks.reserve(additional / CHUNK + 1);
    }

    pub(crate) fn push(&mut self, symbol: Symbol) {
        match self.chunks.last_mut() {
            Some(last) if last.len() < CHUNK => Arc::make_mut(last).push(symbol),
            _ => {
                let mut chunk = Vec::with_capacity(CHUNK);
                chunk.push(symbol);
                self.chunks.push(Arc::new(chunk));
            }
        }
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &Symbol> + Clone {
        self.chunks.iter().flat_map(|chunk| chunk.iter())
    }

    /// The symbols numbered `range`, in order.
    pub(crate) fn range(&self, range: Range<usize>) -> impl Iterator<Item = &Symbol> + Clone {
        let first = range.start / CHUNK;
        let last = range.end.div_ceil(CHUNK).max(first);
        self.chunks[first..last]
            .iter()
            .enumerate()
            .flat_map(move |(at, chunk)| {
                let start = (first + at) * CHUNK;
                let from = range.start.saturating_sub(start).min(chunk.len());
                let to = range.end.saturating_sub(start).min(chunk.len());
                chunk[from..to.max(from)].iter()
            })
    }
}

impl std::ops::Index<usize> for Arena {
    type Output = Symbol;

    #[inline]
    fn index(&self, index: usize) -> &Symbol {
        &self.chunks[index / CHUNK][index % CHUNK]
    }
}

impl std::ops::IndexMut<usize> for Arena {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut Symbol {
        &mut Arc::make_mut(&mut self.chunks[index / CHUNK])[index % CHUNK]
    }
}

impl std::fmt::Debug for Arena {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbol::{Detail, SymbolKind, Symbols};

    fn of(count: usize) -> Arena {
        let mut symbols = Symbols::new();
        for at in 0..count {
            symbols.add(
                SymbolKind::Namespace,
                format!("n{at}"),
                None,
                Detail::Namespace,
            );
        }
        symbols.symbols
    }

    fn numbers<'a>(symbols: impl Iterator<Item = &'a Symbol>) -> Vec<usize> {
        symbols.map(|symbol| symbol.id.index()).collect()
    }

    #[test]
    fn a_range_is_the_symbols_so_numbered() {
        for count in [0, 1, CHUNK - 1, CHUNK, CHUNK + 1, 2 * CHUNK, 2 * CHUNK + 7] {
            let arena = of(count);
            assert_eq!(arena.len(), count);
            assert_eq!(numbers(arena.iter()), (0..count).collect::<Vec<_>>());
            for start in [0, 1, CHUNK - 1, CHUNK, CHUNK + 3, count] {
                for end in [0, 1, CHUNK, CHUNK + 1, 2 * CHUNK, count] {
                    if start <= end && end <= count {
                        let ranged = numbers(arena.range(start..end));
                        assert_eq!(ranged, (start..end).collect::<Vec<_>>(), "{start}..{end}");
                    }
                }
            }
        }
    }

    #[test]
    fn a_change_copies_the_chunk_it_is_in_and_no_other() {
        let first = of(3 * CHUNK);
        let mut second = first.clone();
        second[CHUNK + 5].name = "other".to_string();
        assert_eq!(first[CHUNK + 5].name, format!("n{}", CHUNK + 5));
        assert_eq!(second[CHUNK + 5].name, "other");
        let shared = |at: usize| Arc::ptr_eq(&first.chunks[at], &second.chunks[at]);
        assert_eq!([shared(0), shared(1), shared(2)], [true, false, true]);
    }
}
