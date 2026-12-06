//! Local receipts for verified module bytes. The original objects remain authoritative.
use super::{Location, Segment};
use object::Object;
use std::{
    collections::HashMap,
    fs::{self, File},
    io::{Read, Write},
    path::{Path, PathBuf},
};

pub const IMAGE_RECEIPT_PREFIX: &str = "image-v1-";

pub fn image_receipt_digest(path: &Path, key: &blake3::Hash) -> Option<blake3::Hash> {
    let record = fs::read(path).ok()?;
    let (digest, checksum) = record.split_at_checked(32)?;
    if checksum != blake3::keyed_hash(key.as_bytes(), digest).as_bytes() {
        return None;
    }
    Some(blake3::Hash::from_bytes(digest.try_into().ok()?))
}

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

    pub fn image_key(&self, entry: &str, objects: &[blake3::Hash]) -> blake3::Hash {
        let mut hash = blake3::Hasher::new_derive_key("Proverb audited native executable v1");
        hash.update(self.tool.as_bytes());
        hash.update(&(entry.len() as u64).to_le_bytes());
        hash.update(entry.as_bytes());
        for digest in objects {
            hash.update(digest.as_bytes());
        }
        hash.finalize()
    }

    fn image_receipt(&self, key: &blake3::Hash) -> PathBuf {
        self.directory.join(format!("{IMAGE_RECEIPT_PREFIX}{key}"))
    }

    // The receipt binds the content address to the exact ordered link request.
    // A copied receipt cannot substitute another request's executable.
    fn image_digest(&self, key: &blake3::Hash) -> Option<blake3::Hash> {
        image_receipt_digest(&self.image_receipt(key), key)
    }

    pub fn matches_image(&self, key: &blake3::Hash, digest: &blake3::Hash) -> bool {
        self.image_digest(key).as_ref() == Some(digest)
    }

    fn generation(&self, digest: &blake3::Hash) -> PathBuf {
        self.directory.join(format!("generation-{digest}"))
    }

    /// Keep identical linker inputs distinct across placement histories.
    pub fn history_key(request: &blake3::Hash, base: Option<&blake3::Hash>) -> blake3::Hash {
        let mut hash = blake3::Hasher::new_derive_key("Proverb executable lineage v1");
        hash.update(request.as_bytes());
        if let Some(base) = base {
            hash.update(base.as_bytes());
        }
        hash.finalize()
    }

    pub fn historical_image(&self, key: &blake3::Hash) -> Option<(File, blake3::Hash)> {
        let digest = self.image_digest(key)?;
        Some((File::open(self.generation(&digest)).ok()?, digest))
    }

    pub fn remember_image(
        &self,
        key: &blake3::Hash,
        history: Option<&blake3::Hash>,
        image: &[u8],
        digest: &blake3::Hash,
        candidate: &File,
    ) -> std::io::Result<()> {
        let guard = File::open(&self.directory)?;
        guard.lock_shared()?;
        let path = self.generation(digest);
        if !fs::read(&path).is_ok_and(|stored| blake3::hash(&stored) == *digest) {
            // Published outputs are writable by the caller. Give the cache a
            // separate inode even when both paths are on the same filesystem.
            let mut copy = tempfile::NamedTempFile::new_in(&self.directory)?;
            if rustix::fs::ioctl_ficlone(copy.as_file(), candidate).is_err() {
                copy.write_all(image)?;
            }
            copy.persist(&path)?;
        }
        for key in std::iter::once(key).chain(history) {
            let mut tmp = tempfile::NamedTempFile::new_in(&self.directory)?;
            tmp.write_all(digest.as_bytes())?;
            tmp.write_all(blake3::keyed_hash(key.as_bytes(), digest.as_bytes()).as_bytes())?;
            tmp.persist(self.image_receipt(key))?;
        }
        Ok(())
    }

    pub fn key(
        &self,
        object: &blake3::Hash,
        placements: &[Segment],
        bindings: &blake3::Hasher,
    ) -> blake3::Hash {
        let mut h = blake3::Hasher::new_derive_key("Proverb native module output v2");
        h.update(self.tool.as_bytes());
        h.update(object.as_bytes());
        h.update(&(placements.len() as u64).to_le_bytes());
        for seg in placements {
            h.update(&seg.address.to_le_bytes());
        }
        h.update(bindings.finalize().as_bytes());
        h.finalize()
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
