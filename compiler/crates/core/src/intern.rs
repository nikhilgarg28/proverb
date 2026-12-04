//! Names as numbers, and the hash used for them.
//!
//! A name is a `u32`. The names of declarations are numbered once for the
//! whole program, before any function is checked, and that table is then
//! only read. The names that occur only inside a function body are numbered
//! by that function's own `Scope`, above the program's numbers, so functions
//! can be lowered and checked on separate threads without sharing a table.
//!
//! The checker makes names of its own: `$0`, `$1`, … for values it knows
//! nothing about. Those are numbers with the top bit set. A program that
//! spells such a name itself gets the same number, so that the checker's
//! behaviour does not depend on which representation a name has.

use std::borrow::Cow;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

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

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Name(pub(crate) u32);

const FRESH: u32 = 1 << 31;

/// No name, in a table indexed by name.
pub(crate) const NONE: u32 = u32::MAX;

impl Name {
    /// The checker's `n`th name of its own, `$n`. `None` when they run out.
    pub fn fresh(n: u32) -> Option<Name> {
        (n < FRESH).then_some(Name(FRESH | n))
    }

    fn as_fresh(self) -> Option<u32> {
        (self.0 & FRESH != 0).then_some(self.0 & !FRESH)
    }

    /// The position of this name in a table over the program's names.
    #[inline]
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// If `s` is exactly what `Name::fresh(n)` is written as, `n`.
fn fresh_form(s: &str) -> Option<u32> {
    let digits = s.strip_prefix('$')?;
    let canonical = !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && (digits.len() == 1 || !digits.starts_with('0'));
    if !canonical {
        return None;
    }
    digits.parse::<u32>().ok().filter(|n| *n < FRESH)
}

macro_rules! known {
    ($($id:ident = $n:literal $text:literal,)*) => {
        $(pub const $id: Name = Name($n);)*
        const KNOWN: &[&str] = &[$($text),*];
    };
}

// The names the checker itself gives meaning to. Their numbers are their
// positions in this list.
known! {
    ADD = 0 "add",
    MUL = 1 "mul",
    SUB = 2 "sub",
    DIV = 3 "div",
    LT = 4 "lt",
    NE = 5 "ne",
    EQ = 6 "eq",
    NOT = 7 "not",
    UNIT = 8 "()",
    HOLE = 9 "_",
    ALIVE = 10 "Alive",
    RESULT = 11 "result",
    LE = 12 "le",
    INDEX = 13 "index",
    UPDATE = 14 "update",
    SLICE = 15 "slice",
    SPLICE = 16 "splice",
    LEN = 17 "len",
    ARR = 18 "arr",
    NEG = 19 "neg",
    FN = 20 "fn",
    TRUE = 21 "true",
    FALSE = 22 "false",
    // the head of the term for a permission or place state that was never
    // set; the model writes such a term `#token:k` or `#place:p`
    STATE = 23 "#state",
    FINAL_RESULT = 24 "final result",
    MOD = 25 "mod",
    SHL32 = 26 "shl32",
    SHR32 = 27 "shr32",
    BAND = 28 "band",
    BOR = 29 "bor",
    BXOR = 30 "bxor",
}

/// The names of a program's declarations.
pub struct Names<'p> {
    map: FxMap<Cow<'p, str>, u32>,
    text: Vec<Cow<'p, str>>,
    /// where a name made of two pieces is put together
    scratch: String,
}

impl<'p> Default for Names<'p> {
    fn default() -> Self {
        let mut names = Names {
            map: FxMap::default(),
            text: Vec::new(),
            scratch: String::new(),
        };
        for (i, k) in KNOWN.iter().enumerate() {
            let n = names.intern(k);
            debug_assert_eq!(n.0 as usize, i);
        }
        names
    }
}

impl<'p> Names<'p> {
    pub fn intern(&mut self, s: &'p str) -> Name {
        self.intern_cow(Cow::Borrowed(s))
    }

    /// A name the program does not spell in one piece, such as `final x`.
    pub fn intern_owned(&mut self, s: String) -> Name {
        self.intern_cow(Cow::Owned(s))
    }

    /// The name `prefix` followed by `s`, such as `final x`; a string is
    /// made only for a name not seen before.
    pub fn intern_joined(&mut self, prefix: &str, s: &str) -> Name {
        let mut joined = std::mem::take(&mut self.scratch);
        joined.clear();
        joined.push_str(prefix);
        joined.push_str(s);
        let n = match fresh_form(&joined) {
            Some(n) => Name(FRESH | n),
            None => match self.map.get(joined.as_str()) {
                Some(&i) => Name(i),
                None => self.intern_cow(Cow::Owned(joined.clone())),
            },
        };
        self.scratch = joined;
        n
    }

    /// Room for `n` more names.
    pub fn reserve(&mut self, n: usize) {
        self.map.reserve(n);
        self.text.reserve(n);
    }

    fn intern_cow(&mut self, s: Cow<'p, str>) -> Name {
        if let Some(n) = fresh_form(&s) {
            return Name(FRESH | n);
        }
        if let Some(&i) = self.map.get(&*s) {
            return Name(i);
        }
        let i = self.text.len() as u32;
        self.text.push(s.clone());
        self.map.insert(s, i);
        Name(i)
    }

    #[inline]
    pub fn get(&self, s: &str) -> Option<Name> {
        self.map.get(s).map(|&i| Name(i))
    }

    pub fn len(&self) -> usize {
        self.text.len()
    }

    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }
}

/// The names that occur only in one function body.
#[derive(Default)]
pub struct Scope<'p> {
    base: u32,
    map: FxMap<&'p str, u32>,
    text: Vec<&'p str>,
}

impl<'p> Scope<'p> {
    /// Start a function: forget the last one's names.
    pub fn reset(&mut self, names: &Names<'_>) {
        self.base = names.len() as u32;
        self.map.clear();
        self.text.clear();
    }

    pub fn resolve(&mut self, names: &Names<'_>, s: &'p str) -> Name {
        if let Some(n) = fresh_form(s) {
            return Name(FRESH | n);
        }
        // Most names in a body are its own. A name is put in this table
        // only after the program's table was found not to have it, so
        // looking here first cannot hide a name of the program.
        if let Some(&i) = self.map.get(s) {
            return Name(i);
        }
        if let Some(n) = names.get(s) {
            return n;
        }
        let i = self.base + self.text.len() as u32;
        self.text.push(s);
        self.map.insert(s, i);
        Name(i)
    }

    /// How a name is written, for a message.
    pub fn show(&self, names: &Names<'_>, n: Name) -> String {
        if let Some(k) = n.as_fresh() {
            return format!("${k}");
        }
        if let Some(s) = names.text.get(n.index()) {
            return s.to_string();
        }
        match self.text.get((n.0.wrapping_sub(self.base)) as usize) {
            Some(s) if n.0 >= self.base => s.to_string(),
            _ => format!("<name {}>", n.0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_spelled_fresh_name_is_the_fresh_name() {
        let mut names = Names::default();
        assert_eq!(names.intern("$7"), Name::fresh(7).unwrap());
        assert_eq!(
            names.intern_owned("$0".to_string()),
            Name::fresh(0).unwrap()
        );
        // not what `fresh` writes, so ordinary names
        let a = names.intern("$07");
        let b = names.intern("$");
        let c = names.intern("$x");
        assert!(a.as_fresh().is_none() && b.as_fresh().is_none() && c.as_fresh().is_none());
        assert!(a != b && b != c);
    }

    #[test]
    fn known_names_have_their_numbers() {
        let names = Names::default();
        assert_eq!(names.get("eq"), Some(EQ));
        assert_eq!(names.get("result"), Some(RESULT));
        assert_eq!(names.get("()"), Some(UNIT));
    }

    #[test]
    fn a_scope_numbers_above_the_program_and_forgets() {
        let mut names = Names::default();
        let f = names.intern("f");
        let mut scope = Scope::default();
        scope.reset(&names);
        assert_eq!(scope.resolve(&names, "f"), f);
        let x = scope.resolve(&names, "x");
        assert!(x.index() >= names.len());
        assert_eq!(scope.resolve(&names, "x"), x);
        assert_eq!(scope.show(&names, x), "x");
        scope.reset(&names);
        let y = scope.resolve(&names, "y");
        assert_eq!(y, x, "numbers are reused by the next function");
        assert_eq!(scope.show(&names, y), "y");
    }
}
