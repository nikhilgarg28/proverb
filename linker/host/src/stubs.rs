//! Stable slots for references to the compiler's canonical function symbols.
//! The section holding body symbols may move. Stubs have a separate VA range.
use super::{PAGE, Result, Segment};
use std::{
    collections::{BTreeSet, HashMap},
    fs::{self, File},
    io::{self, Write},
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

fn load(path: &Path) -> Result<Vec<String>> {
    let text = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e.into()),
    };
    let (hash, body) = text.split_once('\n').ok_or("missing stub index header")?;
    if blake3::hash(body.as_bytes()).to_hex().as_str() != hash {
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

fn slots(needed: &BTreeSet<&str>, dir: Option<&Path>) -> Result<Vec<String>> {
    let Some(dir) = dir else {
        return Ok(needed.iter().map(|s| (*s).to_owned()).collect());
    };
    fs::create_dir_all(dir)?;
    let lock = File::options()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(dir.join("stub-index.lock"))?;
    lock.lock()?;
    let path = dir.join("stub-index-v1");
    let mut all = load(&path).unwrap_or_else(|e| {
        eprintln!("rebuilding stub index: {e}");
        Vec::new()
    });
    let known: BTreeSet<&str> = all.iter().map(String::as_str).collect();
    let new: Vec<_> = needed.difference(&known).map(|s| (*s).to_owned()).collect();
    if !new.is_empty() {
        all.extend(new);
        if all.len() > LIMIT {
            return Err("stub slot budget exhausted".into());
        }
        let body = all.join("\n");
        let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
        writeln!(tmp, "{}", blake3::hash(body.as_bytes()))?;
        tmp.write_all(body.as_bytes())?;
        tmp.persist(path)?;
    }
    Ok(all)
}

pub fn is_canonical(name: &str) -> bool {
    valid(name)
}

pub fn install(
    needed: &BTreeSet<&str>,
    dir: Option<&Path>,
    globals: &mut HashMap<&str, (u64, u32, bool)>,
    image: &mut Vec<u8>,
    segments: &mut Vec<Segment>,
) -> Result<HashMap<String, u64>> {
    let mut bindings = HashMap::new();
    if needed.is_empty() {
        return Ok(bindings);
    }
    let names = slots(needed, dir)?;
    if image.len() as u64 >= STUB_ADDRESS || names.len() > LIMIT {
        return Err("stub arena out of range".into());
    }
    let offset = image
        .len()
        .checked_next_multiple_of(PAGE)
        .ok_or("stub offset overflow")?;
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
