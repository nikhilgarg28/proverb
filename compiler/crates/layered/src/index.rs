//! Rows found by a key instead of a search through their list.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// A row that is looked up by a key.
///
/// A key is a hash of what the row is looked up by. Rows with different
/// names can share one, so a reader still compares what it asked for.
pub trait Keyed {
    fn key(&self) -> u64;
    /// What else the row is looked up by.
    fn other_keys(&self) -> impl Iterator<Item = u64> {
        std::iter::empty()
    }
}
impl<T: Keyed> Keyed for std::sync::Arc<T> {
    fn key(&self) -> u64 {
        (**self).key()
    }
    fn other_keys(&self) -> impl Iterator<Item = u64> {
        (**self).other_keys()
    }
}

/// Keys are hashes already.
#[derive(Default)]
struct Hashed(u64);

impl Hasher for Hashed {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!("only keys are hashed")
    }
    fn write_u64(&mut self, key: u64) {
        self.0 = key;
    }
}

/// The positions of a list's rows by key, those of one key in list order.
#[derive(Default)]
pub(crate) struct Index {
    /// where in `rows` a key's positions start and how many they are
    ranges: HashMap<u64, (u32, u32), BuildHasherDefault<Hashed>>,
    rows: Vec<u32>,
}

impl Index {
    pub(crate) fn of<'a, T: Keyed + 'a>(rows: impl Iterator<Item = (u32, &'a T)>) -> Self {
        let mut keyed: Vec<(u64, u32)> = vec![];
        for (i, row) in rows {
            keyed.push((row.key(), i));
            keyed.extend(row.other_keys().map(|key| (key, i)));
        }
        keyed.sort_unstable();
        let mut index = Self {
            ranges: HashMap::with_capacity_and_hasher(keyed.len(), Default::default()),
            rows: Vec::with_capacity(keyed.len()),
        };
        for of_key in keyed.chunk_by(|a, b| a.0 == b.0) {
            let start = index.rows.len() as u32;
            index.rows.extend(of_key.iter().map(|&(_, i)| i));
            index
                .ranges
                .insert(of_key[0].0, (start, of_key.len() as u32));
        }
        index
    }

    pub(crate) fn rows(&self, key: u64) -> &[u32] {
        self.ranges.get(&key).map_or(&[], |&(start, len)| {
            &self.rows[start as usize..(start + len) as usize]
        })
    }
}
