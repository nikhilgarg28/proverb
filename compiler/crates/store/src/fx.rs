//! The multiply-and-rotate hash used by rustc, for the in-memory indexes.
//! Keys are terms of the program being compiled, not chosen by an adversary
//! who gains anything from collisions. No hash is written to a file.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default, Clone, Copy)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add(u64::from(i));
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add(u64::from(i));
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add(i);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }
    #[inline]
    fn write_isize(&mut self, i: isize) {
        self.add(i as u64);
    }
    /// A table picks a slot by the low bits, and a multiply carries nothing
    /// down to them: a word's high half would not count. The high bits
    /// depend on every bit, so they go low, as in rustc-hash 2.
    #[inline]
    fn finish(&self) -> u64 {
        self.hash.rotate_left(26)
    }
}

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::hash::BuildHasher;

    /// Keys that differ in one word only, as one function applied to many
    /// arguments, spread over the low bits.
    #[test]
    fn each_word_reaches_the_low_bits() {
        let slot = |key: [u32; 4]| BuildHasherDefault::<FxHasher>::default().hash_one(key) & 0xfff;
        for word in 0..4 {
            let slots: HashSet<u64> = (0..4096)
                .map(|i| {
                    let mut key = [3, 7, 7, 7];
                    key[word] = i;
                    slot(key)
                })
                .collect();
            // Random slots would be about 2,589 different ones. Without the
            // rotation the second word reaches 32.
            assert!(slots.len() > 1000, "word {word}: {}", slots.len());
        }
    }
}
