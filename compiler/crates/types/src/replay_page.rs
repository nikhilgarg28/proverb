//! Immutable restart pages. Only directory lookup is shared on a hit.
//! Each worker validates and decodes its own row against this revision.
use super::{Candidate, History, Identity, Payload, Prefetched, Revision, SourceCache};
use std::sync::{
    Arc, Mutex, OnceLock,
    atomic::{AtomicUsize, Ordering::Relaxed},
};

type Member = Option<(Identity, Identity)>;
const STAGE: &str = "typed-revision-v4";
const MAX_BYTES: usize = 1024 * 1024;

pub(crate) struct Page {
    key: Identity,
    count: usize,
    matched: AtomicUsize,
    rows: Rows,
}

enum Rows {
    Stored(Stored),
    History(Mutex<Vec<Option<History>>>),
}

// One absolute end offset per job, preceded by the first payload offset.
// Equal offsets denote an absent row. Never decode across row boundaries.
fn row(bytes: &[u8], index: usize) -> Option<&[u8]> {
    let offset =
        |i: usize| Some(u32::from_le_bytes(bytes.get(i * 4..i * 4 + 4)?.try_into().ok()?) as usize);
    let start = offset(index)?;
    if start < offset(0)? {
        return None;
    }
    bytes
        .get(start..offset(index + 1)?)
        .filter(|s| !s.is_empty())
}

// The first table has one selector per declaration. The second has
// independently framed, immutable dependency sets and body bytes.
// Numeric recipe indices have no meaning outside this single page.
type Selector = (
    Identity,
    Identity,
    Revision,
    usize,
    Vec<crate::keys::Key>,
    Revision,
);
struct Stored {
    bytes: Vec<u8>,
    split: usize,
    recipes: Vec<OnceLock<Option<Arc<Payload>>>>,
    shared: bool,
}

fn append<T: serde::Serialize>(
    mut bytes: Vec<u8>,
    table: usize,
    index: usize,
    value: Option<&T>,
) -> Option<Vec<u8>> {
    if let Some(v) = value {
        bytes = postcard::to_extend(v, bytes).ok()?;
        if bytes.len() > MAX_BYTES {
            return None;
        }
    }
    let end = (bytes.len() - table) as u32;
    let offset = table + 4 * (index + 1);
    bytes[offset..offset + 4].copy_from_slice(&end.to_le_bytes());
    Some(bytes)
}

fn pack<'a>(entries: impl ExactSizeIterator<Item = Option<&'a Candidate>>) -> Option<Vec<u8>> {
    let header = (entries.len() + 1) * 4;
    let mut bytes = vec![0; header];
    bytes[..4].copy_from_slice(&(header as u32).to_le_bytes());
    let mut index = super::FastMap::default();
    let mut recipes = Vec::new();
    for (i, entry) in entries.enumerate() {
        let selector = if let Some(c) = entry {
            if c.wire.bytes.len() > MAX_BYTES {
                return None;
            }
            let id = *index.entry(c.wire.bytes.as_slice()).or_insert_with(|| {
                recipes.push(c.wire.bytes.as_slice());
                recipes.len() - 1
            });
            Some((c.archive, c.slot, c.content, id, &c.keys, c.revision))
        } else {
            None
        };
        bytes = append(bytes, 0, i, selector.as_ref())?;
    }
    if recipes.is_empty() {
        return None;
    }
    let split = bytes.len();
    let header = (recipes.len() + 1) * 4;
    bytes.resize(split + header, 0);
    bytes[split..split + 4].copy_from_slice(&(header as u32).to_le_bytes());
    for (i, recipe) in recipes.into_iter().enumerate() {
        bytes = append(bytes, split, i, Some(&recipe))?;
    }
    Some(bytes)
}

impl Stored {
    fn open(bytes: Vec<u8>, jobs: usize) -> Option<Self> {
        let offset =
            |at: usize| Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?) as usize);
        let split = offset(jobs * 4)?;
        if bytes.len() > MAX_BYTES || offset(0)? != (jobs + 1) * 4 || split < offset(0)? {
            return None;
        }
        let header = offset(split)?;
        if !header.is_multiple_of(4)
            || !(8..=(jobs + 1) * 4).contains(&header)
            || split + header > bytes.len()
        {
            return None;
        }
        let recipes: Vec<_> = (1..header / 4).map(|_| OnceLock::new()).collect();
        Some(Self {
            bytes,
            split,
            shared: recipes.len() * 2 <= jobs,
            recipes,
        })
    }

    // Always validate the consumer, even when another declaration
    // already faulted in the same payload. Read sets can differ.
    fn demand(
        &self,
        index: usize,
        input: (Identity, Identity, Revision),
        validate: impl FnOnce(&[crate::keys::Key], Revision) -> bool,
    ) -> Option<Candidate> {
        let (archive, slot, content) = input;
        let ((a, s, c, id, keys, revision), rest) =
            postcard::take_from_bytes::<Selector>(row(&self.bytes[..self.split], index)?).ok()?;
        if !rest.is_empty() || (a, s, c) != input || !validate(&keys, revision) {
            return None;
        }
        let wire = self
            .recipes
            .get(id)?
            .get_or_init(|| {
                let (bytes, tail) =
                    postcard::take_from_bytes::<&[u8]>(row(&self.bytes[self.split..], id)?).ok()?;
                tail.is_empty()
                    .then(|| Arc::new(Payload::new(bytes.to_vec(), self.shared)))
            })
            .clone()?;
        Some(Candidate {
            archive,
            slot,
            content,
            keys,
            revision,
            wire,
        })
    }
}

impl Page {
    pub fn open(
        cache: &dyn SourceCache,
        current: &crate::keys::Current<'_>,
        members: &[Member],
        content: impl Fn(usize) -> Revision,
    ) -> Self {
        let mut hash = blake3::Hasher::new();
        let mut count = 0;
        for member in members {
            if let Some((archive, slot)) = member {
                count += 1;
                hash.update(&[1]).update(archive).update(slot);
            } else {
                hash.update(&[0]);
            }
        }
        let key = *hash.finalize().as_bytes();
        let rows = if cache.resident().is_some()
            && count > 0
            && let Some(bytes) = cache.read(STAGE, key, key, [0; 32])
            && let Some(stored) = Stored::open(bytes, members.len())
        {
            Rows::Stored(stored)
        } else {
            let inputs = members
                .iter()
                .enumerate()
                .map(|(i, m)| m.map(|(a, s)| (a, s, content(i))))
                .collect::<Vec<_>>();
            let rows = cache
                .body_reader()
                .and_then(|reader| super::prefetch(reader, current, &inputs))
                .unwrap_or_default();
            Rows::History(Mutex::new(rows))
        };
        Self {
            key,
            count,
            matched: AtomicUsize::new(0),
            rows,
        }
    }

    pub fn take(
        &self,
        index: usize,
        current: &crate::keys::Current<'_>,
        input: impl FnOnce() -> Option<(Identity, Identity, Revision)>,
    ) -> Option<Prefetched> {
        match &self.rows {
            Rows::History(rows) => rows
                .lock()
                .unwrap()
                .get_mut(index)?
                .take()
                .map(Prefetched::History),
            Rows::Stored(stored) => {
                let c = stored.demand(index, input()?, |keys, revision| {
                    current.list(keys) == Some(revision)
                })?;
                self.matched.fetch_add(1, Relaxed);
                Some(Prefetched::Restart(Arc::new(c)))
            }
        }
    }

    pub fn recipe_counts(&self) -> (usize, usize) {
        match &self.rows {
            Rows::History(_) => (0, 0),
            Rows::Stored(s) => (
                s.recipes.len(),
                s.recipes.iter().filter(|v| v.get().is_some()).count(),
            ),
        }
    }

    pub fn matches(&self) -> usize {
        self.matched.load(Relaxed)
    }

    pub fn publish<'a>(
        &self,
        cache: &dyn SourceCache,
        entries: impl ExactSizeIterator<Item = Option<&'a Candidate>>,
    ) -> bool {
        let bytes = (self.matches() * 2 < self.count).then(|| pack(entries));
        let Some(bytes) = bytes.flatten() else {
            return false;
        };
        cache.write(STAGE, self.key, self.key, [0; 32], bytes);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn candidate(slot: u8, payload: u8) -> Candidate {
        Candidate {
            archive: [0; 32],
            slot: [slot; 32],
            content: [slot; 32],
            keys: vec![],
            revision: [slot; 32],
            wire: Arc::new(Payload::new(vec![payload], false)),
        }
    }
    fn input(slot: u8) -> (Identity, Identity, Revision) {
        ([0; 32], [slot; 32], [slot; 32])
    }

    #[test]
    fn indexed_rows_isolate_missing_and_damaged_entries() {
        let a = candidate(1, 5);
        let b = candidate(2, 6);
        let mut bytes = pack([Some(&a), None, Some(&b)].into_iter()).unwrap();
        bytes[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        let mut stored = Stored::open(bytes, 3).unwrap();
        assert!(stored.demand(0, input(1), |_, _| true).is_none());
        assert!(stored.demand(1, input(1), |_, _| true).is_none());
        assert_eq!(
            stored.demand(2, input(2), |_, _| true).unwrap().wire.bytes,
            [6]
        );
        stored.bytes.pop();
        let short = Stored::open(stored.bytes, 3).unwrap();
        assert!(short.demand(2, input(2), |_, _| true).is_none());
    }

    #[test]
    fn demand_checks_content_before_shared_payload_and_revalidates_each_target() {
        let a = candidate(1, 5);
        let b = candidate(2, 5);
        let c = candidate(3, 6);
        let bytes = pack([Some(&a), Some(&b), Some(&c)].into_iter()).unwrap();
        let stored = Stored::open(bytes.clone(), 3).unwrap();
        assert_eq!(stored.recipes.len(), 2);
        let mut changed = input(1);
        changed.2 = [9; 32];
        assert!(stored.demand(0, changed, |_, _| panic!()).is_none());
        assert!(stored.recipes.iter().all(|r| r.get().is_none()));
        let first = stored.demand(0, input(1), |_, _| true).unwrap();
        assert!(
            stored
                .demand(1, input(2), |_, rev| rev == [1; 32])
                .is_none()
        );
        let second = stored.demand(1, input(2), |_, rev| rev == [2; 32]).unwrap();
        assert!(Arc::ptr_eq(&first.wire, &second.wire));
        assert_ne!(first.slot, second.slot);
        assert!(stored.recipes[1].get().is_none());
        let next = Stored::open(bytes, 3).unwrap();
        assert!(next.demand(0, input(1), |_, _| false).is_none());
        assert!(next.demand(1, input(2), |_, _| true).is_some());
    }
}
