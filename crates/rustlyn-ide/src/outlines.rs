//! The outline of every file of a project, kept in one file between builds
//! of the index.
//!
//! One file for all of them, not one for each: a large project has thirty
//! thousand, and creating, renaming and later opening as many small files
//! took several times as long as parsing the sources did. The whole of it is
//! read when the index is built and written again when any outline changed,
//! which is one pass over some tens of megabytes. What is not of the project
//! any more goes with the next writing.
//!
//! An outline is good while its source has the length and time it was taken
//! under, and past that while the bytes hash the same: see
//! [`crate::fingerprint`].

use std::collections::HashMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use crate::cache::Cacheable;
use crate::fingerprint::Fingerprint;
use crate::outline::FileOutline;
use crate::wire::{Reader, Writer};

const MAGIC: &[u8] = b"rln-outlines";
/// Of this file; the outlines in it have their own, [`FileOutline::VERSION`].
const VERSION: u32 = 1;

/// Where the outlines are kept.
#[derive(Debug)]
pub struct Outlines {
    /// `None` keeps them in memory instead, for a session without a cache.
    file: Option<PathBuf>,
    memory: Mutex<Vec<u8>>,
}

/// One outline as it is kept.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Kept<'a> {
    pub(crate) print: Fingerprint,
    pub(crate) bytes: &'a [u8],
}

impl Kept<'_> {
    pub(crate) fn outline(&self) -> Option<FileOutline> {
        FileOutline::decode(&mut Reader::new(self.bytes))
    }
}

/// An outline to keep: one that was kept already, or a new one's bytes.
#[derive(Debug)]
pub(crate) enum Keep<'a> {
    Old(&'a [u8]),
    New(Vec<u8>),
}

impl Keep<'_> {
    pub(crate) fn of(outline: &FileOutline) -> Self {
        let mut writer = Writer::new();
        outline.encode(&mut writer);
        Self::New(writer.finish())
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::Old(bytes) => bytes,
            Self::New(bytes) => bytes,
        }
    }
}

impl Outlines {
    /// Outlines kept in `directory` between runs, or in memory for this one.
    #[must_use]
    pub fn new(directory: Option<&Path>) -> Self {
        Self {
            file: directory.map(|directory| directory.join("outlines.bin")),
            memory: Mutex::new(Vec::new()),
        }
    }

    /// Everything kept, to be looked into with [`entries`].
    pub(crate) fn read(&self) -> Vec<u8> {
        match &self.file {
            Some(file) => std::fs::read(file).unwrap_or_default(),
            None => self
                .memory
                .lock()
                .unwrap_or_else(|error| error.into_inner())
                .clone(),
        }
    }

    /// Keeps `outlines`, taken under the options `salt` stands for, and
    /// nothing else. What cannot be written is worked out again next time.
    pub(crate) fn write(&self, salt: u64, outlines: &[(&Path, Fingerprint, Keep<'_>)]) {
        let Some(file) = &self.file else {
            let mut memory = Vec::new();
            if write_to(&mut memory, salt, outlines).is_ok() {
                *self
                    .memory
                    .lock()
                    .unwrap_or_else(|error| error.into_inner()) = memory;
            }
            return;
        };
        if let Some(parent) = file.parent()
            && std::fs::create_dir_all(parent).is_err()
        {
            return;
        }
        // Beside its place and renamed into it: a reader never sees half.
        let partial = file.with_extension(format!("{}.partial", std::process::id()));
        let written = std::fs::File::create(&partial)
            .and_then(|out| {
                let mut out = std::io::BufWriter::with_capacity(1 << 20, out);
                write_to(&mut out, salt, outlines)?;
                out.flush()
            })
            .and_then(|()| std::fs::rename(&partial, file));
        if written.is_err() {
            let _ = std::fs::remove_file(&partial);
            return;
        }
        // What an earlier version kept them in: a file for each, and for
        // each text a source ever had.
        let earlier = file.with_file_name("symbols");
        if earlier.is_dir() {
            std::thread::spawn(move || std::fs::remove_dir_all(earlier));
        }
    }
}

fn write_to(
    out: &mut impl std::io::Write,
    salt: u64,
    outlines: &[(&Path, Fingerprint, Keep<'_>)],
) -> std::io::Result<()> {
    let mut head = Writer::new();
    head.bytes(MAGIC);
    head.u32(VERSION);
    head.u32(FileOutline::VERSION);
    head.u64(salt);
    head.u32(outlines.len() as u32);
    out.write_all(&head.finish())?;
    for (path, print, keep) in outlines {
        let bytes = keep.bytes();
        let mut entry = Writer::new();
        entry.str(&path.to_string_lossy());
        entry.u64(print.stamp.len);
        entry.u128(print.stamp.modified_ns);
        entry.u64(print.hash);
        entry.u32(bytes.len() as u32);
        out.write_all(&entry.finish())?;
        out.write_all(bytes)?;
    }
    Ok(())
}

/// What `bytes` keep, by path: nothing when they are of another version,
/// were taken under other options, or are damaged.
pub(crate) fn entries(bytes: &[u8], salt: u64) -> HashMap<&str, Kept<'_>> {
    read_entries(bytes, salt).unwrap_or_default()
}

fn read_entries(bytes: &[u8], salt: u64) -> Option<HashMap<&str, Kept<'_>>> {
    let mut reader = Reader::new(bytes);
    if reader.bytes()? != MAGIC
        || reader.u32()? != VERSION
        || reader.u32()? != FileOutline::VERSION
        || reader.u64()? != salt
    {
        return None;
    }
    let count = reader.u32()? as usize;
    let mut found = HashMap::with_capacity(count.min(bytes.len() / 32));
    for _ in 0..count {
        let path = reader.str()?;
        let mut print = Fingerprint::default();
        print.stamp.len = reader.u64()?;
        print.stamp.modified_ns = reader.u128()?;
        print.hash = reader.u64()?;
        let bytes = reader.bytes()?;
        found.insert(path, Kept { print, bytes });
    }
    reader.is_done().then_some(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn print(hash: u64) -> Fingerprint {
        Fingerprint {
            hash,
            ..Fingerprint::default()
        }
    }

    #[test]
    fn what_is_kept_is_what_was_written_last() {
        let kept = Outlines::new(None);
        let outline = crate::index::outline_of_text("class A { int x; }");
        let all: Vec<(&Path, Fingerprint, Keep<'_>)> = ["a.cs", "b.cs"]
            .into_iter()
            .zip(1..)
            .map(|(path, hash)| (Path::new(path), print(hash), Keep::of(&outline)))
            .collect();
        kept.write(7, &all);
        let bytes = kept.read();
        let found = entries(&bytes, 7);
        assert_eq!(found.len(), 2);
        assert_eq!(found["b.cs"].print, print(2));
        assert_eq!(found["b.cs"].outline(), Some(outline));

        let one = Keep::Old(found["a.cs"].bytes);
        kept.write(7, &[(Path::new("a.cs"), print(3), one)]);
        let bytes = kept.read();
        assert_eq!(entries(&bytes, 7).len(), 1);
        assert_eq!(entries(&bytes, 7)["a.cs"].print, print(3));
    }

    #[test]
    fn a_damaged_file_and_other_options_keep_nothing() {
        let kept = Outlines::new(None);
        let outline = crate::index::outline_of_text("class A { }");
        kept.write(7, &[(Path::new("a.cs"), print(1), Keep::of(&outline))]);
        let bytes = kept.read();
        assert!(entries(&bytes, 8).is_empty());
        for cut in 0..bytes.len() {
            assert!(entries(&bytes[..cut], 7).is_empty(), "{cut}");
        }
    }
}
