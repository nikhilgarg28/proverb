//! The hash used for the compiler's maps and sets, and values kept once.

use hashbrown::HashTable;
use std::collections::HashMap;
use std::fmt;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::Deref;
use std::sync::RwLock;

/// The multiply-and-rotate hash used by rustc. Keys here are small integers
/// and short strings from the program being compiled; they are not chosen by
/// an adversary who gains anything from collisions.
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
        self.add(i as u64);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add(i as u64);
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
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

/// For a table that is looked up by borrowed parts of its keys.
pub fn hash_of(value: &(impl Hash + ?Sized)) -> u64 {
    use std::hash::BuildHasher;
    BuildHasherDefault::<FxHasher>::default().hash_one(value)
}

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub type FxSet<K> = std::collections::HashSet<K, BuildHasherDefault<FxHasher>>;

/// The one copy of each value that was asked for, for all threads.
///
/// Nothing is ever taken out. So this is for values of which a program has
/// few, and an edit of it adds few: a daemon that sees a million edits holds
/// on to some hundred megabytes. In return a value is a pointer, which is
/// copied, compared and hashed without a look at what it points to.
pub struct Interner<T: 'static>([RwLock<HashTable<&'static Row<T>>>; 64]);

struct Row<T> {
    /// Of the value itself, so that it is the same in every process.
    hash: u64,
    value: T,
}

/// A value of an [`Interner`]. Two of the same interner are equal if they
/// are the same one.
pub struct Interned<T: 'static>(&'static Row<T>);

impl<T> Interner<T> {
    #[allow(clippy::new_without_default)] // for statics
    pub const fn new() -> Self {
        Self([const { RwLock::new(HashTable::new()) }; 64])
    }

    fn shard(&self, hash: u64) -> &RwLock<HashTable<&'static Row<T>>> {
        &self.0[(hash >> 58) as usize]
    }

    /// The value with this hash that is `same`, if somebody asked for it.
    fn find(&self, hash: u64, same: impl Fn(&T) -> bool) -> Option<Interned<T>> {
        let table = self.shard(hash).read().unwrap();
        let row = table.find(hash, |row| row.hash == hash && same(&row.value));
        row.copied().map(Interned)
    }
}

impl<T: Eq + Hash> Interner<T> {
    pub fn intern(&self, value: T) -> Interned<T> {
        let hash = hash_of(&value);
        let found = self.find(hash, |other| *other == value);
        found.unwrap_or_else(|| self.add(hash, value))
    }

    fn add(&self, hash: u64, value: T) -> Interned<T> {
        let mut table = self.shard(hash).write().unwrap();
        // Another thread may have been first.
        let same = |row: &&'static Row<T>| row.hash == hash && row.value == value;
        if let Some(row) = table.find(hash, same) {
            return Interned(row);
        }
        let row: &'static Row<T> = Box::leak(Box::new(Row { hash, value }));
        table.insert_unique(hash, row, |row| row.hash);
        Interned(row)
    }
}

impl<T> Clone for Interned<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Interned<T> {}

impl<T> PartialEq for Interned<T> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl<T> Eq for Interned<T> {}

impl<T> Hash for Interned<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

impl<T> Deref for Interned<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0.value
    }
}

impl<T: fmt::Debug> fmt::Debug for Interned<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.value.fmt(f)
    }
}

impl<T: serde::Serialize> serde::Serialize for Interned<T> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.0.value.serialize(s)
    }
}

/// The name of a declaration, or another text that a program has often.
#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize)]
pub struct Name(Interned<Box<str>>);

static NAMES: Interner<Box<str>> = Interner::new();

impl Name {
    pub fn new(text: &str) -> Self {
        let hash = hash_of(text);
        let found = NAMES.find(hash, |other| **other == *text);
        Self(found.unwrap_or_else(|| NAMES.add(hash, text.into())))
    }

    pub fn as_str(self) -> &'static str {
        &self.0.0.value
    }
}

impl<'de> serde::Deserialize<'de> for Name {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Text;
        impl serde::de::Visitor<'_> for Text {
            type Value = Name;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a string")
            }
            fn visit_str<E: serde::de::Error>(self, text: &str) -> Result<Name, E> {
                Ok(Name::new(text))
            }
        }
        d.deserialize_str(Text)
    }
}

impl From<String> for Name {
    fn from(text: String) -> Self {
        Self::new(&text)
    }
}

impl From<&str> for Name {
    fn from(text: &str) -> Self {
        Self::new(text)
    }
}

impl From<&String> for Name {
    fn from(text: &String) -> Self {
        Self::new(text)
    }
}

impl From<Name> for String {
    fn from(name: Name) -> Self {
        name.as_str().into()
    }
}

/// In the order of the texts.
impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        **self == *other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        **self == **other
    }
}

impl PartialEq<String> for Name {
    fn eq(&self, other: &String) -> bool {
        **self == **other
    }
}

impl PartialEq<Name> for str {
    fn eq(&self, other: &Name) -> bool {
        *self == **other
    }
}

impl PartialEq<Name> for &str {
    fn eq(&self, other: &Name) -> bool {
        **self == **other
    }
}

impl PartialEq<Name> for String {
    fn eq(&self, other: &Name) -> bool {
        **self == **other
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self)
    }
}

#[test]
fn a_name_reads_back_as_the_same_one() {
    for text in ["", "std::perm", "a \"quoted\" name"] {
        let name = Name::new(text);
        let stored = serde_json::to_string(&name).unwrap();
        assert_eq!(stored, serde_json::to_string(text).unwrap());
        assert_eq!(serde_json::from_str::<Name>(&stored).unwrap(), name);
    }
}

#[test]
fn equal_values_are_one_on_every_thread() {
    static LISTS: Interner<Vec<Name>> = Interner::new();
    let list = |i: usize| {
        (0..i % 7)
            .map(|k| Name::new(&format!("n{}", k * i % 5)))
            .collect()
    };
    let made: Vec<Vec<Interned<Vec<Name>>>> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..4)
            .map(|_| scope.spawn(|| (0..200).map(|i| LISTS.intern(list(i))).collect()))
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    for (i, first) in made[0].iter().enumerate() {
        assert_eq!(**first, list(i));
        assert!(made.iter().all(|other| other[i] == *first));
        assert_eq!(hash_of(first), hash_of(&LISTS.intern(list(i))));
        for (j, other) in made[1].iter().enumerate() {
            assert_eq!(first == other, list(i) == list(j));
        }
    }
    assert_eq!(
        serde_json::to_string(&made[0][13]).unwrap(),
        serde_json::to_string(&*made[0][13]).unwrap()
    );
}
