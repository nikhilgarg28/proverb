//! Describe an ordinary object as literal bytes plus matching sections in
//! the base executable. The receiver verifies the complete object's digest.
use object::{Object, ObjectSection};
use std::{
    collections::{HashMap, HashSet},
    fs::File,
    io::{self, Read, Seek, SeekFrom, Write},
    path::Path,
};

pub struct SectionIndex {
    base: File,
    modules: HashMap<[u8; 32], Vec<(u64, usize)>>,
}

impl SectionIndex {
    pub fn load(cache: &Path, generation: &blake3::Hash, base: File) -> Option<Self> {
        const MAX_INDEX: u64 = 64 << 20;
        let mut bytes = Vec::new();
        File::open(cache.join(format!("section-ranges-v2-{generation}")))
            .ok()?
            .take(MAX_INDEX + 1)
            .read_to_end(&mut bytes)
            .ok()?;
        let (check, mut body) = bytes.split_at_checked(32)?;
        if bytes.len() as u64 > MAX_INDEX
            || blake3::keyed_hash(generation.as_bytes(), body).as_bytes() != check
        {
            return None;
        }
        let limit = base.metadata().ok()?.len();
        let mut modules = HashMap::new();
        while !body.is_empty() {
            let (header, rest) = body.split_at_checked(40)?;
            let module = <[u8; 32]>::try_from(&header[..32]).ok()?;
            let count = usize::try_from(u64::from_le_bytes(header[32..].try_into().ok()?)).ok()?;
            let (rows, tail) = rest.split_at_checked(count.checked_mul(16)?)?;
            let mut ranges = Vec::with_capacity(count);
            for row in rows.as_chunks::<16>().0 {
                let offset = u64::from_le_bytes(row[..8].try_into().ok()?);
                let length = u64::from_le_bytes(row[8..].try_into().ok()?);
                if length < 32 || offset.checked_add(length)? > limit {
                    return None;
                }
                ranges.push((offset, usize::try_from(length).ok()?));
            }
            if modules.insert(module, ranges).is_some() {
                return None;
            }
            body = tail;
        }
        Some(Self { base, modules })
    }

    fn matches(&mut self, bytes: &[u8]) -> Option<Vec<(usize, usize, u64)>> {
        let file = object::File::parse(bytes).ok()?;
        let id =
            <[u8; 32]>::try_from(file.section_by_name(".proverb.module.v1")?.data().ok()?).ok()?;
        let previous = self.modules.get(&id)?;
        let sections: Vec<_> = file
            .sections()
            .filter_map(|s| {
                let (offset, size) = s.file_range()?;
                let offset = usize::try_from(offset).ok()?;
                let size = usize::try_from(size).ok()?;
                (size >= 32).then_some((offset, bytes.get(offset..offset.checked_add(size)?)?))
            })
            .collect();
        let needed: HashSet<_> = sections.iter().map(|(_, data)| data.len()).collect();
        let mut hashes = HashMap::new();
        let mut buffer = Vec::new();
        for &(offset, length) in previous {
            if !needed.contains(&length) {
                continue;
            }
            buffer.resize(length, 0);
            if self.base.seek(SeekFrom::Start(offset)).is_ok()
                && self.base.read_exact(&mut buffer).is_ok()
            {
                hashes
                    .entry(blake3::hash(&buffer))
                    .and_modify(|old: &mut u64| *old = (*old).min(offset))
                    .or_insert(offset);
            }
        }
        Some(
            sections
                .into_iter()
                .filter_map(|(offset, data)| {
                    Some((offset, data.len(), *hashes.get(&blake3::hash(data))?))
                })
                .collect(),
        )
    }

    pub fn write_object(&mut self, output: &mut impl Write, bytes: &[u8]) -> io::Result<u64> {
        let mut matches = self.matches(bytes).unwrap_or_default();
        matches.sort_unstable();
        let mut cursor = 0;
        let mut reused = 0;
        for (start, len, base) in matches {
            if start < cursor {
                continue;
            }
            literal(output, &bytes[cursor..start])?;
            output.write_all(&[1])?;
            output.write_all(&(len as u64).to_le_bytes())?;
            output.write_all(&base.to_le_bytes())?;
            reused += len as u64;
            cursor = start + len;
        }
        literal(output, &bytes[cursor..])?;
        Ok(reused)
    }
}

fn literal(output: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    if !bytes.is_empty() {
        output.write_all(&[0])?;
        output.write_all(&(bytes.len() as u64).to_le_bytes())?;
        output.write_all(bytes)?;
    }
    Ok(())
}
