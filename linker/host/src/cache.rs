//! Local receipts for verified module bytes. The original objects remain authoritative.
use super::{Location, Segment};
use object::Object;
use std::{
    collections::{BTreeMap, HashMap},
    fs::{self, File},
    io::{self, Read, Write},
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
}

/// Ordered file extents of linked sections, keyed by object and relocation inputs.
/// The referenced bytes live in the generation's executable image.
#[derive(Default)]
pub struct ModuleIndex(BTreeMap<[u8; 32], Vec<(usize, usize)>>);

impl ModuleIndex {
    const MAX_BYTES: usize = 64 << 20;

    fn path(dir: &Path, generation: &blake3::Hash) -> PathBuf {
        dir.join(format!("module-extents-v1-{generation}"))
    }

    pub fn load(dir: &Path, generation: &blake3::Hash, image_len: usize) -> Option<Self> {
        let file = File::open(Self::path(dir, generation)).ok()?;
        let mut bytes = Vec::new();
        file.take(Self::MAX_BYTES as u64 + 1)
            .read_to_end(&mut bytes)
            .ok()?;
        if bytes.len() > Self::MAX_BYTES {
            return None;
        }
        let (checksum, mut body) = bytes.split_at_checked(32)?;
        if checksum != blake3::keyed_hash(generation.as_bytes(), body).as_bytes() {
            return None;
        }
        let mut modules = BTreeMap::new();
        while !body.is_empty() {
            let (header, rest) = body.split_at_checked(40)?;
            let (key, count) = header.split_at(32);
            let count = usize::try_from(u64::from_le_bytes(count.try_into().ok()?)).ok()?;
            let (rows, rest) = rest.split_at_checked(count.checked_mul(16)?)?;
            let mut extents = Vec::with_capacity(count);
            for row in rows.as_chunks::<16>().0 {
                let (start, size) = row.split_at(8);
                let start = usize::try_from(u64::from_le_bytes(start.try_into().ok()?)).ok()?;
                let size = usize::try_from(u64::from_le_bytes(size.try_into().ok()?)).ok()?;
                if start.checked_add(size)? > image_len {
                    return None;
                }
                extents.push((start, size));
            }
            if modules.insert(key.try_into().ok()?, extents).is_some() {
                return None;
            }
            body = rest;
        }
        Some(Self(modules))
    }

    pub fn save(&self, dir: &Path, generation: &blake3::Hash) -> io::Result<()> {
        let mut bytes = Vec::new();
        for (key, extents) in &self.0 {
            bytes.extend_from_slice(key);
            bytes.extend_from_slice(&(extents.len() as u64).to_le_bytes());
            for &(offset, size) in extents {
                bytes.extend_from_slice(&(offset as u64).to_le_bytes());
                bytes.extend_from_slice(&(size as u64).to_le_bytes());
            }
        }
        if bytes.len() > Self::MAX_BYTES - 32 {
            return Ok(());
        }
        let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
        tmp.write_all(blake3::keyed_hash(generation.as_bytes(), &bytes).as_bytes())?;
        tmp.write_all(&bytes)?;
        tmp.persist(Self::path(dir, generation))?;
        Ok(())
    }

    pub fn record(&mut self, key: &blake3::Hash, sections: &[Segment]) {
        self.0.insert(
            *key.as_bytes(),
            sections.iter().map(|s| (s.offset, s.size)).collect(),
        );
    }

    pub fn recover(
        &self,
        key: &blake3::Hash,
        sections: &[Segment],
        base: &[u8],
        image: &mut [u8],
    ) -> bool {
        let Some(extents) = self.0.get(key.as_bytes()) else {
            return false;
        };
        if extents.len() != sections.len()
            || extents.iter().zip(sections).any(|(&(start, size), s)| {
                size != s.size || start.checked_add(size).is_none_or(|end| end > base.len())
            })
        {
            return false;
        }
        for (&(start, size), s) in extents.iter().zip(sections) {
            image[s.offset..s.offset + size].copy_from_slice(&base[start..start + size]);
        }
        true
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
