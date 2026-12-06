//! Local receipts for verified module bytes. The original objects remain authoritative.
use super::{Location, Segment};
use object::{Object, ObjectSymbol};
use std::{
    collections::HashMap,
    fs::{self, File},
    io::{Read, Write},
    path::{Path, PathBuf},
};

pub struct Cache {
    directory: PathBuf,
    tool: blake3::Hash,
}

impl Cache {
    pub fn directory(&self) -> &Path {
        &self.directory
    }
    pub fn open(directory: &Path) -> Option<Self> {
        fs::create_dir_all(directory).ok()?;
        Some(Self {
            directory: directory.to_owned(),
            tool: proverb_build_identity::current()?,
        })
    }

    pub fn image_key(&self, entry: &str, inputs: &[Vec<u8>]) -> blake3::Hash {
        let mut hash = blake3::Hasher::new_derive_key("Proverb audited native executable v1");
        hash.update(self.tool.as_bytes());
        hash.update(&(entry.len() as u64).to_le_bytes());
        hash.update(entry.as_bytes());
        for input in inputs {
            hash.update(blake3::hash(input).as_bytes());
        }
        hash.finalize()
    }

    fn image_receipt(&self, key: &blake3::Hash) -> PathBuf {
        self.directory.join(format!("image-v1-{key}"))
    }

    pub fn matches_image(&self, key: &blake3::Hash, image: &[u8]) -> bool {
        fs::read(self.image_receipt(key))
            .is_ok_and(|receipt| receipt == blake3::keyed_hash(key.as_bytes(), image).as_bytes())
    }

    pub fn remember_image(&self, key: &blake3::Hash, image: &[u8]) -> std::io::Result<()> {
        let mut tmp = tempfile::NamedTempFile::new_in(&self.directory)?;
        tmp.write_all(blake3::keyed_hash(key.as_bytes(), image).as_bytes())?;
        tmp.persist(self.image_receipt(key))?;
        Ok(())
    }

    pub fn key(
        &self,
        bytes: &[u8],
        object: &object::File<'_>,
        placements: &[Segment],
        globals: &HashMap<&str, (u64, u32, bool)>,
    ) -> Option<blake3::Hash> {
        let mut h = blake3::Hasher::new_derive_key("Proverb native module output v1");
        h.update(self.tool.as_bytes());
        h.update(blake3::hash(bytes).as_bytes());
        h.update(&(placements.len() as u64).to_le_bytes());
        for seg in placements {
            h.update(&seg.address.to_le_bytes());
        }
        // Local definitions, relocation kinds, offsets and addends are already in bytes.
        // Only imports can bind outside this object in the supported relocation subset.
        for symbol in object
            .symbols()
            .filter(|s| s.is_undefined() || s.name().is_ok_and(super::stubs::is_canonical))
        {
            let resolved = globals.get(symbol.name().ok()?).map(|g| g.0);
            h.update(&[u8::from(resolved.is_some())]);
            h.update(&resolved.unwrap_or_default().to_le_bytes());
        }
        Some(h.finalize())
    }

    pub fn recover(&self, key: blake3::Hash, segments: &[Segment], image: &mut [u8]) -> bool {
        let len: usize = segments.iter().map(|s| s.size).sum();
        let path = self.directory.join(key.to_hex().as_str());
        let Ok(mut f) = File::open(path) else {
            return false;
        };
        if f.metadata().map(|m| m.len()).ok() != Some(len as u64 + 32) {
            return false;
        }
        let mut data = vec![0; len];
        let mut digest = [0; 32];
        if f.read_exact(&mut digest).is_err()
            || f.read_exact(&mut data).is_err()
            || blake3::keyed_hash(key.as_bytes(), &data).as_bytes() != &digest
        {
            return false;
        }
        let mut start = 0;
        for s in segments {
            image[s.offset..s.offset + s.size].copy_from_slice(&data[start..start + s.size]);
            start += s.size;
        }
        true
    }

    pub fn remember(
        &self,
        key: blake3::Hash,
        segments: &[Segment],
        image: &[u8],
    ) -> std::io::Result<()> {
        let mut h = blake3::Hasher::new_keyed(key.as_bytes());
        for s in segments {
            h.update(&image[s.offset..s.offset + s.size]);
        }
        let mut tmp = tempfile::NamedTempFile::new_in(&self.directory)?;
        tmp.write_all(h.finalize().as_bytes())?;
        for s in segments {
            tmp.write_all(&image[s.offset..s.offset + s.size])?;
        }
        tmp.persist(self.directory.join(key.to_hex().as_str()))?;
        Ok(())
    }
}

pub fn ordered_sections(
    module: usize,
    file: &object::File<'_>,
    sections: &HashMap<Location, Segment>,
) -> Vec<Segment> {
    use object::ObjectSection;
    file.sections()
        .filter_map(|s| sections.get(&(module, s.index())).copied())
        .collect()
}
