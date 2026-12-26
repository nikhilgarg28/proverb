//! The resolved standard library as the toolchain stores it. Its files,
//! items and syntax nodes keep their numbers, which are the same in every
//! program.

use super::{File, FileNames, ModuleId, Resolved, StdPrefix, TraitImport, World, in_parallel};
use proverb_syntax::{Expansion, Parsed};
use proverb_target::Target;
use serde::{Deserialize, Serialize};

/// Everything but the files, which are most of the bytes and are read in
/// parallel.
type Tables = (Target, World, Vec<FileNames>, Vec<TraitImport>);

#[derive(Serialize)]
struct FileOut<'a> {
    module: ModuleId,
    path: &'a str,
    text: &'a str,
    /// `Parsed::encode_clean`
    syntax: &'a [u8],
    ordinals: Option<&'a [(u32, u32)]>,
    expansion: Option<&'a Expansion>,
    expanded_derives: &'a [u32],
}

/// [`FileOut`], read back.
#[derive(Deserialize)]
struct FileIn<'a> {
    module: ModuleId,
    path: &'a str,
    text: &'a str,
    syntax: &'a [u8],
    ordinals: Option<Vec<(u32, u32)>>,
    expansion: Option<Expansion>,
    expanded_derives: Box<[u32]>,
}

impl FileIn<'_> {
    fn read(bytes: &[u8]) -> Option<File> {
        let file: FileIn = postcard::from_bytes(bytes).ok()?;
        let mut parsed = Parsed::decode_clean(file.text, file.syntax)?;
        parsed.ordinals = file.ordinals;
        Some(File {
            module: file.module,
            path: file.path.into(),
            text: file.text.into(),
            parsed,
            expansion: file.expansion,
            expanded_derives: file.expanded_derives,
        })
    }
}

fn encoded(file: &File) -> Option<Vec<u8>> {
    // `encode_clean` takes a tree that counts its own declarations. This
    // one's count from before selection is stored beside it.
    let mut parsed = file.parsed.clone();
    let ordinals = parsed.ordinals.take();
    postcard::to_allocvec(&FileOut {
        module: file.module,
        path: &file.path,
        text: &file.text,
        syntax: &parsed.encode_clean()?,
        ordinals: ordinals.as_deref(),
        expansion: file.expansion.as_ref(),
        expanded_derives: &file.expanded_derives,
    })
    .ok()
}

impl StdPrefix {
    /// The bytes [`StdPrefix::read`] takes. `None` when a file of the
    /// library has a syntax error.
    pub fn write(&self) -> Option<Vec<u8>> {
        let r = &self.resolved;
        let files: Option<Vec<_>> = r.world.files.iter().map(encoded).collect();
        let tables = (self.target, &r.world, &r.files, &r.trait_imports);
        postcard::to_allocvec(&(postcard::to_allocvec(&tables).ok()?, files?)).ok()
    }

    /// The library written as `bytes`, or `None` when they are damaged.
    pub fn read(bytes: &[u8], threads: usize) -> Option<StdPrefix> {
        let (tables, files): (&[u8], Vec<&[u8]>) = postcard::from_bytes(bytes).ok()?;
        let (tables, files) = std::thread::scope(|s| {
            let tables = s.spawn(|| postcard::from_bytes::<Tables>(tables).ok());
            let files = in_parallel(files.len(), threads, |i| FileIn::read(files[i]));
            (tables.join().ok().flatten(), files)
        });
        let (target, mut world, names, trait_imports) = tables?;
        world.files = files.into_iter().collect::<Option<_>>()?;
        if world.files.len() != names.len() {
            return None;
        }
        world.prelude = world.find_prelude();
        Some(StdPrefix {
            resolved: Resolved {
                world,
                files: names,
                trait_imports,
            },
            target,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each table of std's own hash has an order of its own, in one process
    /// too.
    #[test]
    fn the_same_library_gives_the_same_bytes() {
        let bytes = |threads| StdPrefix::new(Target::host(), threads).write();
        assert!(bytes(1) == bytes(0));
    }

    #[test]
    fn the_resolved_library_reads_back() {
        let made = StdPrefix::new(Target::host(), 0);
        let bytes = made.write().expect("the library has no syntax error");
        let read = StdPrefix::read(&bytes, 0).expect("the library reads back");
        assert_eq!(read.target, made.target);
        let (read, made) = (&read.resolved, &made.resolved);
        assert_eq!(read.world.prelude, made.world.prelude);
        assert_eq!(read.world.lang, made.world.lang);
        assert_eq!(read.world.items.len(), made.world.items.len());
        for (read, made) in read.world.files.iter().zip(&made.world.files) {
            assert_eq!((&read.path, &read.text), (&made.path, &made.text));
            assert_eq!(read.parsed.ordinals, made.parsed.ordinals);
            assert_eq!(read.expansion, made.expansion);
            let tree = |file: &File| {
                let mut parsed = file.parsed.clone();
                parsed.ordinals = None;
                parsed.encode_clean()
            };
            assert_eq!(tree(read), tree(made));
        }
        assert!(StdPrefix::read(&bytes[..bytes.len() - 1], 0).is_none());
    }
}
