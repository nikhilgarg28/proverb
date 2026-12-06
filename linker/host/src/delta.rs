//! Sparse replacement objects against a named base executable. The ordered
//! digest list defines the new inputs, including additions and deletions.
use std::collections::BTreeMap;
use std::io::{BufRead, Read};

fn word(input: &mut impl Read) -> Option<u64> {
    let mut bytes = [0; 8];
    input.read_exact(&mut bytes).ok()?;
    Some(u64::from_le_bytes(bytes))
}

pub fn read(base: Option<&[u8]>, digests: &[blake3::Hash]) -> Option<BTreeMap<usize, Vec<u8>>> {
    let mut input = std::io::stdin().lock();
    let mut generation = [0; 32];
    input.read_exact(&mut generation).ok()?;
    if blake3::hash(base?).as_bytes() != &generation {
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
        let actual = (&mut input).take(length).read_to_end(&mut object).ok()?;
        if actual as u64 != length || blake3::hash(&object) != *expected {
            return None;
        }
        changed.insert(slot, object);
    }
    Some(changed)
}
