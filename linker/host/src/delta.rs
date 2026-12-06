//! Sparse replacement objects against a named base executable. The ordered
//! digest list defines the new inputs, including additions and deletions.
use std::collections::BTreeMap;
use std::io::{BufRead, Read, Write};
use std::path::Path;

pub type ModuleRanges = Vec<([u8; 32], Vec<(usize, usize)>)>;

pub fn save_sections(
    dir: &Path,
    generation: &blake3::Hash,
    modules: &ModuleRanges,
) -> super::Result<()> {
    if modules.is_empty() {
        return Ok(());
    }
    let mut body = Vec::new();
    for (module, sections) in modules {
        body.extend_from_slice(module);
        body.extend_from_slice(&(sections.len() as u64).to_le_bytes());
        for &(offset, length) in sections {
            body.extend_from_slice(&(offset as u64).to_le_bytes());
            body.extend_from_slice(&(length as u64).to_le_bytes());
        }
    }
    let mut temp = tempfile::NamedTempFile::new_in(dir)?;
    temp.write_all(blake3::keyed_hash(generation.as_bytes(), &body).as_bytes())?;
    temp.write_all(&body)?;
    temp.persist(dir.join(format!("section-ranges-v2-{generation}")))?;
    Ok(())
}

fn word(input: &mut impl Read) -> Option<u64> {
    let mut bytes = [0; 8];
    input.read_exact(&mut bytes).ok()?;
    Some(u64::from_le_bytes(bytes))
}

pub fn read(
    base: Option<(&[u8], &blake3::Hash)>,
    digests: &[blake3::Hash],
    sections: bool,
) -> Option<BTreeMap<usize, Vec<u8>>> {
    decode(std::io::stdin().lock(), base?, digests, sections)
}

fn decode(
    mut input: impl BufRead,
    (base, base_digest): (&[u8], &blake3::Hash),
    digests: &[blake3::Hash],
    sections: bool,
) -> Option<BTreeMap<usize, Vec<u8>>> {
    let mut generation = [0; 32];
    input.read_exact(&mut generation).ok()?;
    if base_digest.as_bytes() != &generation {
        return None;
    }
    let mut changed = BTreeMap::new();
    while !input.fill_buf().ok()?.is_empty() {
        let slot = usize::try_from(word(&mut input)?).ok()?;
        let expected = digests.get(slot)?;
        if changed
            .last_key_value()
            .is_some_and(|(&last, _)| last >= slot)
        {
            return None;
        }
        let length = word(&mut input)?;
        let mut object = Vec::new();
        if sections {
            // Larger objects remain supported via the ordinary file path.
            if length > 256 << 20 {
                return None;
            }
            while (object.len() as u64) < length {
                let mut tag = [0];
                input.read_exact(&mut tag).ok()?;
                let n = word(&mut input)?;
                if n == 0 || n > length - object.len() as u64 {
                    return None;
                }
                match tag[0] {
                    0 => {
                        if (&mut input).take(n).read_to_end(&mut object).ok()? as u64 != n {
                            return None;
                        }
                    }
                    1 => {
                        let offset = usize::try_from(word(&mut input)?).ok()?;
                        object
                            .extend_from_slice(base.get(offset..offset.checked_add(n as usize)?)?);
                    }
                    _ => return None,
                }
            }
        } else {
            (&mut input).take(length).read_to_end(&mut object).ok()?;
        }
        if object.len() as u64 != length || blake3::hash(&object) != *expected {
            return None;
        }
        changed.insert(slot, object);
    }
    Some(changed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn section_delta_checks_bounds_and_reconstructed_object_identity() {
        let base = b"abcd";
        let base_digest = blake3::hash(base);
        let object = b"bcxy";
        let digests = [blake3::hash(object)];
        let mut packet = base_digest.as_bytes().to_vec();
        packet.extend(0u64.to_le_bytes());
        packet.extend(4u64.to_le_bytes());
        packet.push(1);
        packet.extend(2u64.to_le_bytes());
        let offset = packet.len();
        packet.extend(1u64.to_le_bytes());
        packet.push(0);
        packet.extend(2u64.to_le_bytes());
        packet.extend(b"xy");
        assert_eq!(
            decode(packet.as_slice(), (base, &base_digest), &digests, true).unwrap()[&0],
            object
        );
        for pos in [0, 3, u64::MAX] {
            packet[offset..offset + 8].copy_from_slice(&pos.to_le_bytes());
            assert!(decode(packet.as_slice(), (base, &base_digest), &digests, true).is_none());
        }
    }
}
