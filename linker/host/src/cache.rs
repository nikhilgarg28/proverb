//! Local receipts for verified module bytes. The original objects remain authoritative.
use super::Segment;
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{self, Read, Write},
    path::{Path, PathBuf},
};

pub const IMAGE_RECEIPT_PREFIX: &str = "image-v1-";

pub fn image_receipt_digest(path: &Path, key: &blake3::Hash) -> Option<blake3::Hash> {
    Some(image_receipt(path, key)?.0)
}

fn image_receipt(path: &Path, key: &blake3::Hash) -> Option<(blake3::Hash, Option<blake3::Hash>)> {
    let record = fs::read(path).ok()?;
    let (body, checksum) = record.split_at_checked(record.len().checked_sub(32)?)?;
    if !matches!(body.len(), 32 | 64)
        || checksum != blake3::keyed_hash(key.as_bytes(), body).as_bytes()
    {
        return None;
    }
    let digest = blake3::Hash::from_bytes(body[..32].try_into().ok()?);
    let overlay = <[u8; 32]>::try_from(&body[32..])
        .ok()
        .map(blake3::Hash::from_bytes);
    Some((digest, overlay))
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

    pub fn matches_overlay(
        &self,
        key: &blake3::Hash,
        digest: &blake3::Hash,
        overlay: &blake3::Hash,
    ) -> bool {
        let key = Self::overlay_key(key, digest);
        image_receipt(
            &self.directory.join(format!("overlay-receipt-v1-{key}")),
            &key,
        ) == Some((*digest, Some(*overlay)))
    }

    fn overlay_key(request: &blake3::Hash, image: &blake3::Hash) -> blake3::Hash {
        let mut hash = blake3::Hasher::new_derive_key("Proverb audited code overlay v1");
        hash.update(request.as_bytes());
        hash.update(image.as_bytes());
        hash.finalize()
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
        overlay: Option<blake3::Hash>,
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
        let write_receipt =
            |path: PathBuf, key: &blake3::Hash, overlay: Option<blake3::Hash>| -> io::Result<()> {
                let mut tmp = tempfile::NamedTempFile::new_in(&self.directory)?;
                let mut body = Vec::with_capacity(64);
                body.extend_from_slice(digest.as_bytes());
                if let Some(overlay) = overlay {
                    body.extend_from_slice(overlay.as_bytes());
                }
                tmp.write_all(&body)?;
                tmp.write_all(blake3::keyed_hash(key.as_bytes(), &body).as_bytes())?;
                tmp.persist(path)?;
                Ok(())
            };
        for key in std::iter::once(key).chain(history) {
            write_receipt(self.image_receipt(key), key, None)?;
        }
        if let Some(overlay) = overlay {
            let key = Self::overlay_key(key, digest);
            write_receipt(
                self.directory.join(format!("overlay-receipt-v1-{key}")),
                &key,
                Some(overlay),
            )?;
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
pub struct ModuleIndex(BTreeMap<[u8; 32], Vec<LinkedSection>>);

struct LinkedSection {
    offset: usize,
    size: usize,
    digest: Option<[u8; 32]>,
}

impl ModuleIndex {
    const MAX_BYTES: usize = 64 << 20;

    fn path(dir: &Path, generation: &blake3::Hash) -> PathBuf {
        dir.join(format!("module-extents-v2-{generation}"))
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
            let (header, mut rest) = body.split_at_checked(40)?;
            let (key, count) = header.split_at(32);
            let count = usize::try_from(u64::from_le_bytes(count.try_into().ok()?)).ok()?;
            if count > rest.len() / 16 {
                return None;
            }
            let mut extents = Vec::with_capacity(count);
            for _ in 0..count {
                let (row, following) = rest.split_at_checked(16)?;
                rest = following;
                let (start, size) = row.split_at(8);
                let offset = usize::try_from(u64::from_le_bytes(start.try_into().ok()?)).ok()?;
                let size = usize::try_from(u64::from_le_bytes(size.try_into().ok()?)).ok()?;
                if offset.checked_add(size)? > image_len {
                    return None;
                }
                let digest = if size >= 32 {
                    let (digest, following) = rest.split_at_checked(32)?;
                    rest = following;
                    Some(digest.try_into().ok()?)
                } else {
                    None
                };
                extents.push(LinkedSection {
                    offset,
                    size,
                    digest,
                });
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
            for section in extents {
                bytes.extend_from_slice(&(section.offset as u64).to_le_bytes());
                bytes.extend_from_slice(&(section.size as u64).to_le_bytes());
                if let Some(digest) = &section.digest {
                    bytes.extend_from_slice(digest);
                }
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
            sections
                .iter()
                .map(|s| LinkedSection {
                    offset: s.offset,
                    size: s.size,
                    digest: None,
                })
                .collect(),
        );
    }

    pub fn recover(
        &mut self,
        previous: &Self,
        key: &blake3::Hash,
        sections: &[Segment],
        base: &[u8],
        image: &mut [u8],
    ) -> bool {
        let Some(extents) = previous.0.get(key.as_bytes()) else {
            return false;
        };
        if extents.len() != sections.len()
            || extents.iter().zip(sections).any(|(old, s)| {
                old.size != s.size
                    || old
                        .offset
                        .checked_add(old.size)
                        .is_none_or(|end| end > base.len())
            })
        {
            return false;
        }
        let moved = extents
            .iter()
            .zip(sections)
            .map(|(old, s)| {
                image[s.offset..s.offset + s.size]
                    .copy_from_slice(&base[old.offset..old.offset + old.size]);
                LinkedSection {
                    offset: s.offset,
                    size: s.size,
                    digest: old.digest,
                }
            })
            .collect();
        self.0.insert(*key.as_bytes(), moved);
        true
    }

    /// The driver can reference unchanged bytes when sending a new object.
    /// This table only suggests references; the receiver checks the digest of
    /// the complete reconstructed object before using it.
    pub fn section_bytes(&mut self, image: &[u8]) -> BTreeMap<[u8; 32], u64> {
        let mut bytes = BTreeMap::new();
        for section in self.0.values_mut().flatten().filter(|s| s.size >= 32) {
            let hash = section.digest.get_or_insert_with(|| {
                *blake3::hash(&image[section.offset..section.offset + section.size]).as_bytes()
            });
            let offset = section.offset as u64;
            bytes
                .entry(*hash)
                .and_modify(|pos: &mut u64| *pos = (*pos).min(offset))
                .or_insert(offset);
        }
        bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn carry_section_digests_to_new_file_offsets() {
        let dir = tempfile::tempdir().unwrap();
        let payload = [7; 48];
        let key = blake3::hash(b"module inputs");
        let generation = blake3::hash(&payload);
        let original = Segment {
            offset: 0,
            address: 0x1000,
            size: payload.len(),
            flags: 5,
        };
        let moved = Segment {
            offset: 64,
            ..original
        };
        let mut previous = ModuleIndex::default();
        previous.record(&key, &[original]);
        previous.section_bytes(&payload);
        previous.save(dir.path(), &generation).unwrap();

        let previous = ModuleIndex::load(dir.path(), &generation, payload.len()).unwrap();
        let mut next = ModuleIndex::default();
        let mut image = vec![0; moved.offset + moved.size];
        assert!(next.recover(&previous, &key, &[moved], &payload, &mut image));
        let digest = *blake3::hash(&image[moved.offset..]).as_bytes();
        assert_eq!(image[moved.offset..], payload);
        assert_eq!(next.0[key.as_bytes()][0].digest, Some(digest));
        assert_eq!(next.section_bytes(&image), BTreeMap::from([(digest, 64)]));
    }
}
