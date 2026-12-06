//! Describe an ordinary object as literal bytes plus matching sections in
//! the base executable. The receiver verifies the complete object's digest.
use object::{Object, ObjectSection};
use std::{
    collections::HashMap,
    fs,
    io::{self, Write},
    path::Path,
};

pub struct SectionIndex(HashMap<[u8; 32], u64>);

impl SectionIndex {
    pub fn load(cache: &Path, generation: &blake3::Hash) -> Option<Self> {
        let bytes = fs::read(cache.join(format!("section-bytes-v1-{generation}"))).ok()?;
        let (check, body) = bytes.split_at_checked(32)?;
        let (rows, tail) = body.as_chunks::<40>();
        if !tail.is_empty() || blake3::keyed_hash(generation.as_bytes(), body).as_bytes() != check {
            return None;
        }
        let ranges = rows
            .iter()
            .map(|row| {
                (
                    row[..32].try_into().unwrap(),
                    u64::from_le_bytes(row[32..].try_into().unwrap()),
                )
            })
            .collect();
        Some(Self(ranges))
    }

    pub fn write_object(&self, output: &mut impl Write, bytes: &[u8]) -> io::Result<u64> {
        let mut matches = Vec::new();
        if let Ok(file) = object::File::parse(bytes) {
            for section in file.sections() {
                let Some((offset, length)) = section.file_range() else {
                    continue;
                };
                if length < 32 {
                    continue;
                }
                let Ok(data) = section.data() else { continue };
                if data.len() as u64 != length {
                    continue;
                }
                if let Some(&base) = self.0.get(blake3::hash(data).as_bytes()) {
                    matches.push((offset as usize, data.len(), base));
                }
            }
        }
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
