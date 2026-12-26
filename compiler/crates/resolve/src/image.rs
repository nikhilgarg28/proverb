//! Only the shipped prefix has a closed numbering of files, items and
//! syntax nodes. Session positions and revision identities do not persist.
use super::{File, FileNames, Resolved, StdPrefix, TraitImport, World};
use proverb_syntax::Parsed;
use proverb_target::Target;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

impl Serialize for File {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut parsed = self.parsed.clone();
        let ordinals = parsed.ordinals.take();
        let bytes = parsed
            .encode_clean()
            .ok_or_else(|| serde::ser::Error::custom("unclean library syntax"))?;
        (
            self.module,
            &self.path,
            self.text.as_str(),
            bytes,
            ordinals.as_deref(),
            &self.expansion,
            &self.expanded_derives,
            self.text.map().zip(self.text.physical()),
        )
            .serialize(serializer)
    }
}

// Match File's serialized tuple, borrowing the node block until we
// can bind its range to the exact immutable owner used for decoding.
#[derive(Deserialize)]
struct StoredFile<'a> {
    module: super::ModuleId,
    path: String,
    text: &'a str,
    syntax: &'a [u8],
    ordinals: Option<Vec<(u32, u32)>>,
    expansion: Option<proverb_syntax::Expansion>,
    expanded_derives: Box<[u32]>,
    /// For a file whose closures were rewritten, how it was written.
    written: Option<(proverb_syntax::SourceMap, &'a str)>,
}

impl StoredFile<'_> {
    fn bind(self, mut parsed: Parsed) -> File {
        parsed.ordinals = self.ordinals.map(Into::into);
        let text = match self.written {
            Some((map, written)) => {
                proverb_syntax::SourceText::from(written).rewritten(self.text.into(), map)
            }
            None => self.text.into(),
        };
        File {
            module: self.module,
            path: self.path,
            text,
            parsed,
            expansion: self.expansion,
            expanded_derives: self.expanded_derives,
        }
    }
}
impl<'de> Deserialize<'de> for File {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let file = StoredFile::deserialize(deserializer)?;
        let parsed = Parsed::decode_clean(file.text, file.syntax)
            .ok_or_else(|| serde::de::Error::custom("invalid library syntax"))?;
        Ok(file.bind(parsed))
    }
}

impl StdPrefix {
    /// Keep file payloads separate from owned world metadata. Only the
    /// toolchain writer pays for splitting them out.
    pub fn write_image(&self) -> Result<Vec<u8>, postcard::Error> {
        let r = &self.resolved;
        let mut world = r.world.clone();
        let sources = std::mem::take(&mut world.files);
        postcard::to_allocvec(&(self.target, world, &r.files, &r.trait_imports, sources))
    }

    pub fn read_image(image: bytes::Bytes) -> Option<Self> {
        type Image<'a> = (
            Target,
            World,
            Vec<FileNames>,
            Vec<TraitImport>,
            Vec<StoredFile<'a>>,
        );
        let ((target, mut world, files, trait_imports, sources), tail) =
            postcard::take_from_bytes::<Image>(&image).ok()?;
        if !tail.is_empty() || !world.files.is_empty() || files.len() != sources.len() {
            return None;
        }
        for source in sources {
            let parsed = Parsed::decode_library(source.text, image.slice_ref(source.syntax))?;
            world.files.push(source.bind(parsed));
        }
        world.prelude = world.find_prelude();
        Some(Self::alone(
            Resolved {
                epoch: None,
                revision: None,
                world,
                files,
                trait_imports,
            },
            target,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A table with a random hash has an order of its own, in one process
    /// too, and what is stored may not differ from run to run.
    #[test]
    fn the_same_library_gives_the_same_bytes() {
        let bytes = |threads| {
            StdPrefix::organized(Target::host(), threads)
                .write_image()
                .unwrap()
        };
        assert!(bytes(1) == bytes(0));
    }

    #[test]
    fn the_resolved_library_reads_back() {
        let made = StdPrefix::organized(Target::host(), 0);
        let bytes = bytes::Bytes::from(made.write_image().expect("no syntax error"));
        let read = StdPrefix::read_image(bytes.clone()).expect("the library reads back");
        assert_eq!(read.target(), made.target());
        let (read, made) = (&read.resolved, &made.resolved);
        assert_eq!(read.world.prelude, made.world.prelude);
        assert_eq!(read.world.lang, made.world.lang);
        assert_eq!(read.world.items.len(), made.world.items.len());
        for (read, made) in read.world.files.iter().zip(&made.world.files) {
            assert_eq!(read.path, made.path);
            assert_eq!(read.text.as_str(), made.text.as_str());
            assert_eq!(read.parsed.ordinals, made.parsed.ordinals);
            assert_eq!(read.expansion, made.expansion);
            let tree = |file: &File| {
                let mut parsed = file.parsed.clone();
                parsed.ordinals = None;
                parsed.encode_clean()
            };
            assert_eq!(tree(read), tree(made));
        }
        assert!(StdPrefix::read_image(bytes.slice(..bytes.len() - 1)).is_none());
    }
}
