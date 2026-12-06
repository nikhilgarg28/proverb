//! Stable slots for references to the compiler's canonical function symbols.
//! The section holding body symbols may move. Stubs have a separate VA range.
use super::{PAGE, Result, Segment};
use std::{
    collections::{BTreeSet, HashMap},
    fs,
    io::Write,
    path::Path,
};

const STUB_ADDRESS: u64 = 1 << 30;
const STRIDE: usize = 16;
const LIMIT: usize = 262144;

fn valid(name: &str) -> bool {
    name.strip_prefix("pv_dev_").is_some_and(|s| {
        !s.is_empty() && s.len() % 2 == 0 && s.bytes().all(|b| b.is_ascii_hexdigit())
    })
}

fn path(dir: &Path, generation: &blake3::Hash) -> std::path::PathBuf {
    dir.join(format!("stubs-v3-{generation}"))
}

fn load(dir: &Path, generation: &blake3::Hash) -> Result<Vec<String>> {
    let text = fs::read_to_string(path(dir, generation))?;
    let (hash, body) = text.split_once('\n').ok_or("missing stub index header")?;
    if blake3::keyed_hash(generation.as_bytes(), body.as_bytes())
        .to_hex()
        .as_str()
        != hash
    {
        return Err("stub index checksum mismatch".into());
    }
    let names: Vec<_> = body.lines().map(str::to_owned).collect();
    if names.len() > LIMIT
        || names.iter().any(|s| !valid(s))
        || names.iter().collect::<BTreeSet<_>>().len() != names.len()
    {
        return Err("invalid stub index".into());
    }
    Ok(names)
}

pub fn previous(dir: &Path, generation: &blake3::Hash) -> Vec<String> {
    load(dir, generation).unwrap_or_default()
}

pub fn save(dir: &Path, generation: &blake3::Hash, names: &[String]) -> Result<()> {
    let body = names.join("\n");
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    writeln!(
        tmp,
        "{}",
        blake3::keyed_hash(generation.as_bytes(), body.as_bytes())
    )?;
    tmp.write_all(body.as_bytes())?;
    tmp.persist(path(dir, generation))?;
    Ok(())
}

pub fn slots(needed: &BTreeSet<&str>, previous: &[String]) -> Result<Vec<String>> {
    assign_slots(needed, previous, LIMIT)
}

fn assign_slots(needed: &BTreeSet<&str>, previous: &[String], limit: usize) -> Result<Vec<String>> {
    if needed.len() > limit {
        return Err("stub slot budget exhausted".into());
    }
    let known: BTreeSet<&str> = previous.iter().map(String::as_str).collect();
    // Index history can exhaust the reservation even when the active image
    // fits. A compact ordering changes bindings, which feed the module receipts.
    if previous.len() + needed.difference(&known).count() > limit {
        return Ok(needed.iter().map(|s| (*s).to_owned()).collect());
    }
    let mut all = previous.to_vec();
    all.extend(needed.difference(&known).map(|s| (*s).to_owned()));
    Ok(all)
}

pub fn is_canonical(name: &str) -> bool {
    valid(name)
}

pub fn install(
    needed: &BTreeSet<&str>,
    names: &[String],
    globals: &mut HashMap<&str, (u64, u32, bool)>,
    image: &mut Vec<u8>,
    segments: &mut Vec<Segment>,
) -> Result<HashMap<String, u64>> {
    let mut bindings = HashMap::new();
    if needed.is_empty() {
        return Ok(bindings);
    }
    if image.len() as u64 >= STUB_ADDRESS || names.len() > LIMIT {
        return Err("stub arena out of range".into());
    }
    let offset = image
        .len()
        .checked_next_multiple_of(PAGE)
        .ok_or("stub offset overflow")?;
    image.resize(offset, 0);
    image.resize(offset + STRIDE * names.len(), 0xcc);
    for (i, name) in names.iter().enumerate() {
        if !needed.contains(name.as_str()) {
            continue;
        }
        let info = globals
            .get_mut(name.as_str())
            .ok_or("unresolved canonical symbol")?;
        if info.1 & 1 == 0 || !info.2 {
            return Err("invalid canonical function entry".into());
        }
        let addr = STUB_ADDRESS + (i * STRIDE) as u64;
        let displacement = i32::try_from(i128::from(info.0) - i128::from(addr + 5))?;
        let at = offset + i * STRIDE;
        image[at] = 0xe9;
        image[at + 1..at + 5].copy_from_slice(&displacement.to_le_bytes());
        info.0 = addr;
        bindings.insert(name.clone(), addr);
    }
    segments.push(Segment {
        offset,
        address: STUB_ADDRESS,
        size: STRIDE * names.len(),
        flags: 5,
    });
    Ok(bindings)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_history_compacts_but_live_overflow_falls_back() {
        let initial = ["pv_dev_61", "pv_dev_62"].map(str::to_owned);
        let retained = BTreeSet::from(["pv_dev_62"]);
        assert_eq!(assign_slots(&retained, &initial, 2).unwrap(), initial);
        let changed = BTreeSet::from(["pv_dev_62", "pv_dev_63"]);
        assert_eq!(
            assign_slots(&changed, &initial, 2).unwrap(),
            ["pv_dev_62", "pv_dev_63"]
        );
        assert!(assign_slots(&changed, &initial, 1).is_err());
    }

    #[test]
    fn generation_bound_stub_order() {
        let dir = tempfile::tempdir().unwrap();
        let first = blake3::hash(b"first");
        let second = blake3::hash(b"second");
        let names = vec!["pv_dev_61".to_owned()];
        save(dir.path(), &first, &names).unwrap();
        assert_eq!(previous(dir.path(), &first), names);
        fs::copy(path(dir.path(), &first), path(dir.path(), &second)).unwrap();
        assert!(previous(dir.path(), &second).is_empty());
    }
}
