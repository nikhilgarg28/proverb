//! Restart hints. A page is addressed by the identities of its members,
//! independent of body edits. Every row must still pass normal replay.
//! Pages need no transaction with each other or the historical body store.
use super::{Candidate, Identity, Prefetched, Revision, SourceCache};
use std::sync::{Arc, Mutex};

type Input = Option<(Identity, Identity, Revision)>;
const STAGE: &str = "typed-revision-v1";
const MAX_BYTES: usize = 1024 * 1024;

pub(crate) struct Page {
    key: Identity,
    pub matched: usize,
    refresh: bool,
    rows: Mutex<Vec<Option<Prefetched>>>,
}

fn address(inputs: &[Input]) -> Identity {
    let mut hash = blake3::Hasher::new();
    for input in inputs {
        if let Some((archive, slot, _)) = input {
            hash.update(&[1]).update(archive).update(slot);
        } else {
            hash.update(&[0]);
        }
    }
    *hash.finalize().as_bytes()
}

impl Page {
    pub fn open(
        cache: &dyn SourceCache,
        current: &crate::keys::Current<'_>,
        inputs: &mut [Input],
    ) -> Self {
        let key = address(inputs);
        let count = inputs.iter().flatten().count();
        let mut matched = 0;
        let mut rows: Vec<_> = inputs.iter().map(|_| None).collect();
        if cache.resident().is_some()
            && count > 0
            && let Some(bytes) = cache.read(STAGE, key, key, [0; 32])
            && bytes.len() <= MAX_BYTES
            && let Ok(saved) = postcard::from_bytes::<Vec<Option<Candidate>>>(&bytes)
            && saved.len() == inputs.len()
        {
            for ((input, row), entry) in inputs.iter_mut().zip(&mut rows).zip(saved) {
                if let (Some((archive, slot, content)), Some(c)) = (*input, entry)
                    && c.slot == slot
                    && c.content == content
                    && c.valid(archive, current)
                {
                    *row = Some(Prefetched::Restart(Arc::new(c)));
                    *input = None;
                    matched += 1;
                }
            }
        }
        // Only the unresolved subset consults historical directories.
        // Point reads remain available after a transport failure.
        if matched < count
            && let Some(reader) = cache.body_reader()
            && let Some(extra) = super::prefetch(reader, current, inputs)
        {
            for (row, other) in rows.iter_mut().zip(extra) {
                if let Some(history) = other {
                    *row = Some(Prefetched::History(history));
                }
            }
        }
        Self {
            key,
            matched,
            refresh: matched * 2 < count,
            rows: Mutex::new(rows),
        }
    }

    pub fn take(&self, index: usize) -> Option<Prefetched> {
        self.rows.lock().unwrap()[index].take()
    }

    /// Keep the base across small edits. Repack only a missing or mostly
    /// obsolete page. Single edits already publish their individual records.
    pub fn publish<'a>(
        &self,
        cache: &dyn SourceCache,
        entries: impl Iterator<Item = Option<&'a Candidate>>,
    ) -> usize {
        if !self.refresh {
            return 0;
        }
        let entries: Vec<_> = entries.collect();
        if entries.iter().all(Option::is_none)
            || entries
                .iter()
                .flatten()
                .map(|e| e.wire.len())
                .sum::<usize>()
                > MAX_BYTES
        {
            return 0;
        }
        if let Ok(bytes) = postcard::to_allocvec(&entries)
            && bytes.len() <= MAX_BYTES
        {
            cache.write(STAGE, self.key, self.key, [0; 32], bytes);
            return 1;
        }
        0
    }
}
