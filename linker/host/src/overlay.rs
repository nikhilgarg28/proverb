//! A replay recipe from an independently audited ELF image. Bytes outside the
//! recipe's source spans include all ELF metadata and every relocation field.
use super::{Placements, cache::Cache, growth};
use object::{Object, ObjectSection};
use std::{fs, io::Write, ops::Range, path::Path};

const MAX_INDEX: u64 = 64 << 20;

struct Patch {
    source: Range<usize>,
    destination: usize,
}

struct Module {
    size: usize,
    fixed: blake3::Hash,
    patches: Vec<Patch>,
}

pub struct Recipe(Kind);

enum Kind {
    Payload(Vec<Module>),
    Extents(Vec<u8>),
}

fn fixed_bytes(bytes: &[u8], patches: &[Patch]) -> Option<blake3::Hash> {
    let mut cursor = 0;
    let mut hash = blake3::Hasher::new_derive_key("Proverb ELF immutable object spans v1");
    for patch in patches {
        hash.update(bytes.get(cursor..patch.source.start)?);
        cursor = patch.source.end;
    }
    hash.update(bytes.get(cursor..)?);
    Some(hash.finalize())
}

// Prove the source spans cannot include the ELF header, section headers,
// symbol/relocation tables, or payload belonging to any other section.
fn disjoint_file_ranges(bytes: &[u8], file: &object::File<'_>) -> Option<()> {
    if bytes.get(..6) != Some(b"\x7fELF\x02\x01") {
        return None;
    }
    let half = |start| {
        Some(u16::from_le_bytes(
            bytes.get(start..start + 2)?.try_into().ok()?,
        ))
    };
    let shoff = word(bytes.get(40..48)?)?;
    let rows = usize::from(half(60)?);
    if half(52)? != 64 || half(56)? != 0 || half(58)? != 64 || rows == 0 {
        return None;
    }
    let mut ranges = vec![(0, 64), (shoff, shoff.checked_add(rows * 64)?)];
    for (offset, size) in file.sections().filter_map(|s| s.file_range()) {
        let lo = usize::try_from(offset).ok()?;
        let hi = usize::try_from(offset.checked_add(size)?).ok()?;
        if hi > lo {
            ranges.push((lo, hi));
        }
    }
    ranges.sort_unstable();
    let mut end = 0;
    for (start, next) in ranges {
        if start < end || next > bytes.len() {
            return None;
        }
        end = next;
    }
    Some(())
}

impl Recipe {
    pub fn text_spans(
        inputs: &[Vec<u8>],
        spans: Vec<Option<(Range<usize>, usize)>>,
    ) -> Option<Self> {
        if spans.len() != inputs.len() || spans.iter().all(Option::is_none) {
            return None;
        }
        let modules = inputs
            .iter()
            .zip(spans)
            .map(|(bytes, span)| {
                let patches: Vec<_> = span
                    .into_iter()
                    .map(|(source, destination)| Patch {
                        source,
                        destination,
                    })
                    .collect();
                Some(Module {
                    size: bytes.len(),
                    fixed: fixed_bytes(bytes, &patches)?,
                    patches,
                })
            })
            .collect::<Option<_>>()?;
        Some(Self(Kind::Payload(modules)))
    }

    pub fn record(
        inputs: &[Vec<u8>],
        files: &[object::File<'_>],
        placements: &Placements,
    ) -> Option<Self> {
        let mut modules = Vec::with_capacity(inputs.len());
        for (index, (bytes, file)) in inputs.iter().zip(files).enumerate() {
            disjoint_file_ranges(bytes, file)?;
            let mut patches = Vec::new();
            for section in file.sections() {
                let Some(placed) = placements.get(index, section.index()) else {
                    continue;
                };
                let (offset, size) = section.file_range()?;
                let offset = usize::try_from(offset).ok()?;
                if usize::try_from(size).ok()? != placed.size {
                    return None;
                }
                let mut sites: Vec<_> = section.relocations().map(|(site, _)| site).collect();
                sites.sort_unstable();
                let mut start = 0;
                for site in sites {
                    let site = usize::try_from(site).ok()?;
                    if site < start || site.checked_add(4)? > placed.size {
                        return None;
                    }
                    if start < site {
                        patches.push(Patch {
                            source: offset + start..offset + site,
                            destination: placed.offset + start,
                        });
                    }
                    start = site + 4;
                }
                if start < placed.size {
                    patches.push(Patch {
                        source: offset + start..offset + placed.size,
                        destination: placed.offset + start,
                    });
                }
            }
            patches.sort_unstable_by_key(|patch| patch.source.start);
            modules.push(Module {
                size: bytes.len(),
                fixed: fixed_bytes(bytes, &patches)?,
                patches,
            });
        }
        Some(Self(Kind::Payload(modules)))
    }

    pub fn extents(bytes: Vec<u8>) -> Self {
        Self(Kind::Extents(bytes))
    }

    pub fn save(&self, dir: &Path) -> std::io::Result<blake3::Hash> {
        let mut index = Vec::new();
        match &self.0 {
            Kind::Extents(bytes) => {
                index.push(1);
                index.extend_from_slice(bytes);
            }
            Kind::Payload(modules) => {
                index.push(0);
                for module in modules {
                    index.extend_from_slice(module.fixed.as_bytes());
                    for n in [module.size, module.patches.len()] {
                        index.extend_from_slice(&(n as u64).to_le_bytes());
                    }
                    for patch in &module.patches {
                        for n in [patch.source.start, patch.source.end, patch.destination] {
                            index.extend_from_slice(&(n as u64).to_le_bytes());
                        }
                    }
                }
            }
        }
        let hash = blake3::hash(&index);
        save(dir, &format!("overlay-recipe-v2-{hash}"), &index)?;
        Ok(hash)
    }
}

fn read(dir: &Path, name: &str) -> Option<Vec<u8>> {
    use std::io::Read;
    let mut bytes = Vec::new();
    fs::File::open(dir.join(name))
        .ok()?
        .take(MAX_INDEX + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    (bytes.len() as u64 <= MAX_INDEX).then_some(bytes)
}

fn save(dir: &Path, name: &str, bytes: &[u8]) -> std::io::Result<()> {
    if bytes.len() as u64 > MAX_INDEX {
        return Err(std::io::Error::other("overlay index exceeds budget"));
    }
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(bytes)?;
    tmp.persist(dir.join(name))?;
    Ok(())
}

fn digest(bytes: &[u8]) -> Option<blake3::Hash> {
    Some(blake3::Hash::from_bytes(bytes.try_into().ok()?))
}

fn word(bytes: &[u8]) -> Option<usize> {
    usize::try_from(u64::from_le_bytes(bytes.try_into().ok()?)).ok()
}

pub struct State {
    pub anchor: blake3::Hash,
    pub recipe: blake3::Hash,
    pub inputs: Vec<blake3::Hash>,
}

impl State {
    pub fn load(dir: &Path, generation: &blake3::Hash) -> Option<Self> {
        let bytes = read(dir, &format!("overlay-state-v1-{generation}"))?;
        let (checksum, body) = bytes.split_at_checked(32)?;
        if checksum != blake3::keyed_hash(generation.as_bytes(), body).as_bytes() {
            return None;
        }
        let (anchor, rest) = body.split_at_checked(32)?;
        let (recipe, inputs) = rest.split_at_checked(32)?;
        let (inputs, extra) = inputs.as_chunks::<32>();
        if !extra.is_empty() {
            return None;
        }
        Some(Self {
            anchor: digest(anchor)?,
            recipe: digest(recipe)?,
            inputs: inputs
                .iter()
                .copied()
                .map(blake3::Hash::from_bytes)
                .collect(),
        })
    }

    pub fn save(&self, dir: &Path, generation: &blake3::Hash) -> std::io::Result<blake3::Hash> {
        let mut bytes = vec![0; 32];
        bytes.extend_from_slice(self.anchor.as_bytes());
        bytes.extend_from_slice(self.recipe.as_bytes());
        for id in &self.inputs {
            bytes.extend_from_slice(id.as_bytes());
        }
        let checksum = blake3::keyed_hash(generation.as_bytes(), &bytes[32..]);
        bytes[..32].copy_from_slice(checksum.as_bytes());
        save(dir, &format!("overlay-state-v1-{generation}"), &bytes)?;
        Ok(blake3::hash(&bytes[32..]))
    }

    fn seal(&self) -> blake3::Hash {
        let mut hash = blake3::Hasher::new();
        hash.update(self.anchor.as_bytes());
        hash.update(self.recipe.as_bytes());
        for id in &self.inputs {
            hash.update(id.as_bytes());
        }
        hash.finalize()
    }

    pub fn certified(&self, cache: &Cache, generation: &blake3::Hash, entry: &str) -> bool {
        self.certified_request(cache, generation, &cache.image_key(entry, &self.inputs))
    }

    pub fn certified_request(
        &self,
        cache: &Cache,
        generation: &blake3::Hash,
        key: &blake3::Hash,
    ) -> bool {
        cache.matches_overlay(key, generation, &self.seal())
    }

    pub fn apply<'a>(
        &self,
        dir: &Path,
        base: &mut [u8],
        input: impl Fn(usize) -> Option<&'a [u8]>,
        ids: &[blake3::Hash],
    ) -> Option<usize> {
        if ids.len() != self.inputs.len() {
            return None;
        }
        let index = read(dir, &format!("overlay-recipe-v2-{}", self.recipe))?;
        if blake3::hash(&index) != self.recipe {
            return None;
        }
        let (&kind, mut rows) = index.split_first()?;
        match kind {
            0 => (),
            1 => return growth::apply(rows, base, input, &self.inputs, ids),
            _ => return None,
        }
        let mut writes = Vec::new();
        let mut edited = 0;
        for (index, id) in ids.iter().enumerate() {
            let (header, rest) = rows.split_at_checked(48)?;
            let count = word(&header[40..48])?;
            let (patches, remaining) = rest.split_at_checked(count.checked_mul(24)?)?;
            rows = remaining;
            if id == &self.inputs[index] {
                continue;
            }
            let bytes = input(index)?;
            if bytes.len() != word(&header[32..40])? {
                return None;
            }
            let patches: Vec<_> = patches
                .as_chunks::<24>()
                .0
                .iter()
                .map(|row| {
                    Some(Patch {
                        source: word(&row[..8])?..word(&row[8..16])?,
                        destination: word(&row[16..24])?,
                    })
                })
                .collect::<Option<_>>()?;
            if fixed_bytes(bytes, &patches)? != digest(&header[..32])? {
                return None;
            }
            for patch in patches {
                let source = bytes.get(patch.source)?;
                let end = patch.destination.checked_add(source.len())?;
                base.get(patch.destination..end)?;
                writes.push((patch.destination..end, source));
            }
            edited += 1;
        }
        if !rows.is_empty() || edited == 0 {
            return None;
        }
        for (destination, source) in writes {
            base[destination].copy_from_slice(source);
        }
        Some(edited)
    }
}
