//! Immutable restart pages. Only directory lookup is shared on a hit.
//! Each worker validates and decodes its own row against this revision.
use super::{Candidate, History, Identity, Prefetched, Revision, SourceCache};
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicUsize, Ordering::Relaxed},
};

type Member = Option<(Identity, Identity)>;
const STAGE: &str = "typed-revision-v2";
const MAX_BYTES: usize = 1024 * 1024;

pub(crate) struct Page {
    key: Identity,
    count: usize,
    matched: AtomicUsize,
    rows: Rows,
}

enum Rows {
    Stored(Vec<u8>),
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

fn pack<'a>(entries: impl ExactSizeIterator<Item = Option<&'a Candidate>>) -> Option<Vec<u8>> {
    let header = (entries.len() + 1) * 4;
    let mut bytes = vec![0; header];
    bytes[..4].copy_from_slice(&(header as u32).to_le_bytes());
    for (i, entry) in entries.enumerate() {
        if let Some(c) = entry {
            if c.wire.len() > MAX_BYTES - bytes.len() {
                return None;
            }
            bytes = postcard::to_extend(c, bytes).ok()?;
            if bytes.len() > MAX_BYTES {
                return None;
            }
        }
        let end = bytes.len() as u32;
        bytes[i * 4 + 4..i * 4 + 8].copy_from_slice(&end.to_le_bytes());
    }
    (bytes.len() > header).then_some(bytes)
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
            && bytes.len() <= MAX_BYTES
            && bytes.starts_with(&(((members.len() + 1) * 4) as u32).to_le_bytes())
        {
            Rows::Stored(bytes)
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
            Rows::Stored(bytes) => {
                let (archive, slot, content) = input()?;
                let (c, tail) = postcard::take_from_bytes::<Candidate>(row(bytes, index)?).ok()?;
                if !tail.is_empty()
                    || c.slot != slot
                    || c.content != content
                    || !c.valid(archive, current)
                {
                    return None;
                }
                self.matched.fetch_add(1, Relaxed);
                Some(Prefetched::Restart(Arc::new(c)))
            }
        }
    }

    pub fn matches(&self) -> usize {
        self.matched.load(Relaxed)
    }

    pub fn publish<'a>(
        &self,
        cache: &dyn SourceCache,
        entries: impl ExactSizeIterator<Item = Option<&'a Candidate>>,
    ) -> usize {
        if self.matches() * 2 < self.count
            && let Some(bytes) = pack(entries)
        {
            cache.write(STAGE, self.key, self.key, [0; 32], bytes);
            return 1;
        }
        0
    }
}

#[test]
fn indexed_rows_isolate_missing_and_damaged_entries() {
    let candidate = Candidate {
        archive: [0; 32],
        slot: [1; 32],
        content: [2; 32],
        keys: vec![],
        revision: [3; 32],
        wire: vec![5, 6],
    };
    let mut bytes = pack([Some(&candidate), None, Some(&candidate)].into_iter()).unwrap();
    assert_eq!(row(&bytes, 0), row(&bytes, 2));
    assert!(row(&bytes, 1).is_none());
    bytes[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(row(&bytes, 0).is_none());
    let last: Candidate = postcard::from_bytes(row(&bytes, 2).unwrap()).unwrap();
    assert_eq!(last.wire, candidate.wire);
    bytes.pop();
    assert!(row(&bytes, 2).is_none());
}
