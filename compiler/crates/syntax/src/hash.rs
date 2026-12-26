//! The hash of the compiler's own tables, shared by its stages.

use serde::{Serialize, Serializer};
use std::collections::{HashMap, HashSet};

/// A hash for the compiler's own tables: a multiply and a rotate a word,
/// as rustc's `FxHasher`. Like rustc's, it also hashes the names a program
/// declares: names chosen to collide can only slow that program's own
/// build.
#[derive(Default, Clone, Copy)]
pub struct FastHasher(u64);

impl std::hash::Hasher for FastHasher {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for word in words {
            self.add(u64::from_le_bytes(*word));
        }
        if !rest.is_empty() {
            // the remaining bytes, little-endian in a zeroed word
            let word = rest
                .iter()
                .rev()
                .fold(0u64, |word, &byte| (word << 8) | u64::from(byte));
            self.add(word);
        }
    }
    fn write_u8(&mut self, n: u8) {
        self.add(n as u64);
    }
    fn write_u32(&mut self, n: u32) {
        self.add(n as u64);
    }
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }
    /// The high bits, which depend on every bit hashed, go where a table
    /// looks first: a multiply carries nothing down to the low ones.
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

impl FastHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

pub type FastMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<FastHasher>>;

/// Writes a table in the order of its keys: std's own hash differs from run
/// to run, and what is stored may not. For `#[serde(serialize_with)]`.
pub fn sorted_map<K: Serialize + Ord, V: Serialize, H, S: Serializer>(
    map: &HashMap<K, V, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut entries: Vec<_> = map.iter().collect();
    entries.sort_unstable_by_key(|&(key, _)| key);
    serializer.collect_map(entries)
}

/// [`sorted_map`] of sets, each in order too.
pub fn sorted_sets<K: Serialize + Ord, V: Serialize + Ord, H, S: Serializer>(
    map: &HashMap<K, HashSet<V>, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    struct Sorted<'a, V>(&'a HashSet<V>);
    impl<V: Serialize + Ord> Serialize for Sorted<'_, V> {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            sorted_set(self.0, serializer)
        }
    }
    let mut entries: Vec<_> = map.iter().map(|(key, set)| (key, Sorted(set))).collect();
    entries.sort_unstable_by_key(|&(key, _)| key);
    serializer.collect_map(entries)
}

/// Writes a set in order, as [`sorted_map`].
pub fn sorted_set<K: Serialize + Ord, H, S: Serializer>(
    set: &HashSet<K, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut keys: Vec<_> = set.iter().collect();
    keys.sort_unstable();
    serializer.collect_seq(keys)
}
