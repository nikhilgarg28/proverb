//! Virtual extents within each permission class. A saved plan is only a hint:
//! all extents are revalidated and their contents come from the current objects.
use crate::{PAGE, Result};
use std::{collections::BTreeMap, fs, io::Write, path::Path};

pub const ARENA: usize = 1 << 28;
pub type ModuleId = [u8; 32];
pub type Key = (u32, ModuleId);
#[derive(Clone, Copy)]
pub struct Extent {
    pub start: usize,
    pub capacity: usize,
}
pub type Plan = BTreeMap<Key, Extent>;

pub fn request(length: usize, alignment: usize) -> Result<(usize, usize)> {
    let capacity = if length <= PAGE {
        // Object inspection admits nonempty sections only.
        (unsafe { crate::proverb_link_small_class(length as u32) }) as usize
    } else {
        length
            .checked_next_multiple_of(PAGE)
            .ok_or("section slot overflow")?
    };
    Ok((capacity, capacity.min(PAGE).max(alignment)))
}

fn reserve(free: &mut BTreeMap<usize, usize>, size: usize, alignment: usize) -> Result<Extent> {
    let (lo, hi, start) = free
        .iter()
        .find_map(|(&lo, &hi)| {
            let start = lo.checked_next_multiple_of(alignment)?;
            (start.checked_add(size)? <= hi).then_some((lo, hi, start))
        })
        .ok_or("virtual placement arena exhausted")?;
    free.remove(&lo);
    if lo < start {
        free.insert(lo, start);
    }
    if start + size < hi {
        free.insert(start + size, hi);
    }
    Ok(Extent {
        start,
        capacity: size,
    })
}

fn allocate_fresh(requests: &[(Key, usize, usize)], persist: bool) -> Result<(Plan, Vec<usize>)> {
    let mut free = [4, 5, 6].map(|_| BTreeMap::from([(0, ARENA)]));
    let offsets: Vec<_> = requests
        .iter()
        .map(|&((flags, _), size, alignment)| {
            Ok(reserve(&mut free[(flags - 4) as usize], size, alignment)?.start)
        })
        .collect::<Result<_>>()?;
    let plan = if persist {
        let plan: Plan = requests
            .iter()
            .zip(&offsets)
            .map(|(&(key, capacity, _), &start)| (key, Extent { start, capacity }))
            .collect();
        if plan.len() != requests.len() {
            return Err("duplicate placement key".into());
        }
        plan
    } else {
        Plan::new()
    };
    Ok((plan, offsets))
}

fn fit(requests: &[(Key, usize, usize)], previous: &Plan) -> Result<Plan> {
    let mut plan = Plan::new();
    for flags in [4, 5, 6] {
        let mut occupied = Vec::new();
        let mut unplaced = Vec::new();
        for &(key, size, alignment) in requests.iter().filter(|r| r.0.0 == flags) {
            if let Some(old) = previous.get(&key)
                && old.capacity >= size
                && old.start % alignment == 0
            {
                occupied.push((old.start, old.start + old.capacity));
                plan.insert(key, *old);
            } else {
                unplaced.push((key, size, alignment));
            }
        }
        // An arena with no new or growing extents needs no free list.
        if unplaced.is_empty() {
            continue;
        }
        occupied.sort_unstable();
        let mut free = BTreeMap::new();
        let mut cursor = 0;
        for (start, end) in occupied {
            if start > cursor {
                free.insert(cursor, start);
            }
            cursor = end;
        }
        if cursor < ARENA {
            free.insert(cursor, ARENA);
        }
        for (key, size, alignment) in unplaced {
            if plan.contains_key(&key) {
                continue;
            }
            plan.insert(key, reserve(&mut free, size, alignment)?);
        }
    }
    Ok(plan)
}

pub fn allocate(
    requests: &[(Key, usize, usize)],
    previous: Option<&Plan>,
) -> Result<(Plan, Vec<usize>)> {
    let Some(previous) = previous else {
        return allocate_fresh(requests, false);
    };
    if previous.is_empty() {
        return allocate_fresh(requests, true);
    }
    if let Ok(plan) = fit(requests, previous) {
        let occupied: usize = requests.iter().map(|(_, size, _)| *size).sum();
        let mut ends = [0; 3];
        for (&(flags, _), extent) in &plan {
            let end = &mut ends[(flags - 4) as usize];
            *end = (*end).max(extent.start + extent.capacity);
        }
        // Avoid materializing huge empty gaps after a large deletion. Allow
        // one alignment page per segment before applying this space budget.
        if ends.iter().sum::<usize>() <= occupied.saturating_mul(2).saturating_add(3 * PAGE) {
            let offsets = requests.iter().map(|(key, _, _)| plan[key].start).collect();
            return Ok((plan, offsets));
        }
    }
    allocate_fresh(requests, true)
}

fn path(dir: &Path, generation: &blake3::Hash) -> std::path::PathBuf {
    dir.join(format!("placement-v4-{generation}"))
}

pub fn load(dir: &Path, generation: &blake3::Hash) -> Option<Plan> {
    let bytes = fs::read(path(dir, generation)).ok()?;
    let (checksum, body) = bytes.split_at_checked(32)?;
    let (rows, tail) = body.as_chunks::<56>();
    if checksum != blake3::keyed_hash(generation.as_bytes(), body).as_bytes() || !tail.is_empty() {
        return None;
    }
    let mut plan = Plan::new();
    let mut ranges = Vec::new();
    for row in rows {
        let word = |i| u64::from_le_bytes(row[i..i + 8].try_into().unwrap());
        let flags = u32::try_from(word(0)).ok()?;
        let module = row[24..].try_into().ok()?;
        let start = usize::try_from(word(8)).ok()?;
        let capacity = usize::try_from(word(16)).ok()?;
        let end = start.checked_add(capacity)?;
        if !(4..=6).contains(&flags)
            || end > ARENA
            || plan
                .insert((flags, module), Extent { start, capacity })
                .is_some()
        {
            return None;
        }
        ranges.push((flags, start, end));
    }
    ranges.sort_unstable();
    let mut last = None;
    for (flags, start, end) in ranges {
        let cursor = last
            .filter(|&(prior, _)| prior == flags)
            .map_or(0, |(_, end)| end);
        // The arena bound above covers start and end since capacity is unsigned.
        // The Proverb kernel accepts scalar words and accesses no host memory.
        if !unsafe {
            crate::proverb_link_extent_fits(cursor, start as u32, end as u32, ARENA as u32)
        } {
            return None;
        }
        last = Some((flags, end as u32));
    }
    Some(plan)
}

pub fn save(dir: &Path, generation: &blake3::Hash, plan: &Plan) -> Result<()> {
    let mut bytes = Vec::with_capacity(plan.len() * 56);
    for (&(flags, module), ext) in plan {
        for word in [flags as u64, ext.start as u64, ext.capacity as u64] {
            bytes.extend(word.to_le_bytes());
        }
        bytes.extend(module);
    }
    let mut temp = tempfile::NamedTempFile::new_in(dir)?;
    temp.write_all(blake3::keyed_hash(generation.as_bytes(), &bytes).as_bytes())?;
    temp.write_all(&bytes)?;
    temp.persist(path(dir, generation))?;
    Ok(())
}

pub fn base(flags: u32) -> u64 {
    PAGE as u64 + (flags - 4) as u64 * ARENA as u64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn growth_releases_old_slot_and_preserves_later_neighbors() {
        let mut requests = vec![
            ((5, [0; 32]), 16, 16),
            ((5, [1; 32]), 16, 16),
            ((5, [2; 32]), 16, 16),
        ];
        let (base, _) = allocate(&requests, Some(&Plan::new())).unwrap();
        requests[0] = ((5, [0; 32]), PAGE, PAGE);
        requests.push(((5, [3; 32]), 16, 16));
        let (next, _) = allocate(&requests, Some(&base)).unwrap();
        assert_eq!(next[&(5, [1; 32])].start, base[&(5, [1; 32])].start);
        assert_eq!(next[&(5, [2; 32])].start, base[&(5, [2; 32])].start);
        assert_eq!(next[&(5, [3; 32])].start, base[&(5, [0; 32])].start);
        assert_eq!(next[&(5, [0; 32])].start, PAGE);
    }

    #[test]
    fn generation_checks_reject_overlaps_even_with_valid_checksum() {
        let dir = tempfile::tempdir().unwrap();
        let image = &blake3::hash(b"generation");
        let mut plan = Plan::new();
        plan.insert(
            (5, [0; 32]),
            Extent {
                start: 0,
                capacity: 32,
            },
        );
        plan.insert(
            (5, [1; 32]),
            Extent {
                start: 16,
                capacity: 32,
            },
        );
        save(dir.path(), image, &plan).unwrap();
        assert!(load(dir.path(), image).is_none());
        assert!(load(dir.path(), &blake3::hash(b"other generation")).is_none());
    }

    #[test]
    fn copied_valid_sidecar_cannot_seed_another_generation() {
        let dir = tempfile::tempdir().unwrap();
        let old = blake3::hash(b"old");
        let new = blake3::hash(b"new");
        let (plan, _) = allocate(&[((5, [1; 32]), 64, 16)], Some(&Plan::new())).unwrap();
        save(dir.path(), &old, &plan).unwrap();
        assert!(load(dir.path(), &old).is_some());
        fs::copy(path(dir.path(), &old), path(dir.path(), &new)).unwrap();
        assert!(load(dir.path(), &new).is_none());
    }

    #[test]
    fn stale_permission_and_owner_cannot_satisfy_an_extent_request() {
        let dir = tempfile::tempdir().unwrap();
        let generation = blake3::hash(b"stale ownership");
        let old = Extent {
            start: PAGE,
            capacity: 16,
        };
        let key = (5, [1; 32]);
        for stale in [(4, key.1), (5, [2; 32]), (7, key.1)] {
            save(dir.path(), &generation, &Plan::from([(stale, old)])).unwrap();
            let loaded = load(dir.path(), &generation);
            assert_eq!(loaded.is_some(), stale.0 != 7);
            let (plan, _) = allocate(&[(key, 16, 16)], Some(&loaded.unwrap_or_default())).unwrap();
            assert_eq!(plan.len(), 1);
            assert_eq!(plan[&key].start, 0);
        }
    }

    #[test]
    fn decoder_agrees_with_lean_on_extent_pairs() {
        let expected = include_str!("../../model/extent-pairs.txt").trim();
        let dir = tempfile::tempdir().unwrap();
        let generation = blake3::hash(b"pair oracle");
        let mut results = String::new();
        for a in [0, 1, 15, 16, ARENA - 1] {
            for n in [0, 1, 2, 16] {
                for b in [0, 1, 15, 16, ARENA - 1] {
                    for m in [0, 1, 2, 16] {
                        let plan = Plan::from([
                            (
                                (5, [0; 32]),
                                Extent {
                                    start: a,
                                    capacity: n,
                                },
                            ),
                            (
                                (5, [1; 32]),
                                Extent {
                                    start: b,
                                    capacity: m,
                                },
                            ),
                        ]);
                        save(dir.path(), &generation, &plan).unwrap();
                        let accepted = load(dir.path(), &generation).is_some();
                        results.push(if accepted { '1' } else { '0' });
                    }
                }
            }
        }
        assert_eq!(results, expected);
    }

    #[test]
    fn excessive_slack_rebuilds_a_compact_plan() {
        let old = [(
            (5, [0; 32]),
            Extent {
                start: ARENA - 16,
                capacity: 16,
            },
        )]
        .into_iter()
        .collect();
        let (plan, _) = allocate(&[((5, [0; 32]), 16, 16)], Some(&old)).unwrap();
        assert_eq!(plan[&(5, [0; 32])].start, 0);
    }
}
