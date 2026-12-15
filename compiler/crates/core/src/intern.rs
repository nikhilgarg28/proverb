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
pub type FxSet<K> = std::collections::HashSet<K, BuildHasherDefault<FxHasher>>;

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
    // set; the model writes such a term `#deed:k` or `#place:p`
    STATE = 23 "#state",
    FINAL_RESULT = 24 "final result",
    MOD = 25 "mod",
    SHL32 = 26 "shl32",
    SHR32 = 27 "shr32",
    BAND = 28 "band",
    BOR = 29 "bor",
    BXOR = 30 "bxor",
    ADD_U8 = 31 "add_u8",
    SUB_U8 = 32 "sub_u8",
    MUL_U8 = 33 "mul_u8",
    DIV_U8 = 34 "div_u8",
    MOD_U8 = 35 "mod_u8",
    SHL_U8 = 36 "shl_u8",
    SHR_U8 = 37 "shr_u8",
    BAND_U8 = 38 "band_u8",
    BOR_U8 = 39 "bor_u8",
    BXOR_U8 = 40 "bxor_u8",
    ADD_U16 = 41 "add_u16",
    SUB_U16 = 42 "sub_u16",
    MUL_U16 = 43 "mul_u16",
    DIV_U16 = 44 "div_u16",
    MOD_U16 = 45 "mod_u16",
    SHL_U16 = 46 "shl_u16",
    SHR_U16 = 47 "shr_u16",
    BAND_U16 = 48 "band_u16",
    BOR_U16 = 49 "bor_u16",
    BXOR_U16 = 50 "bxor_u16",
    ADD_U32 = 51 "add_u32",
    SUB_U32 = 52 "sub_u32",
    MUL_U32 = 53 "mul_u32",
    DIV_U32 = 54 "div_u32",
    MOD_U32 = 55 "mod_u32",
    SHL_U32 = 56 "shl_u32",
    SHR_U32 = 57 "shr_u32",
    BAND_U32 = 58 "band_u32",
    BOR_U32 = 59 "bor_u32",
    BXOR_U32 = 60 "bxor_u32",
    ADD_U64 = 61 "add_u64",
    SUB_U64 = 62 "sub_u64",
    MUL_U64 = 63 "mul_u64",
    DIV_U64 = 64 "div_u64",
    MOD_U64 = 65 "mod_u64",
    SHL_U64 = 66 "shl_u64",
    SHR_U64 = 67 "shr_u64",
    BAND_U64 = 68 "band_u64",
    BOR_U64 = 69 "bor_u64",
    BXOR_U64 = 70 "bxor_u64",
    ADD_I8 = 71 "add_i8",
    SUB_I8 = 72 "sub_i8",
    MUL_I8 = 73 "mul_i8",
    DIV_I8 = 74 "div_i8",
    MOD_I8 = 75 "mod_i8",
    SHL_I8 = 76 "shl_i8",
    SHR_I8 = 77 "shr_i8",
    BAND_I8 = 78 "band_i8",
    BOR_I8 = 79 "bor_i8",
    BXOR_I8 = 80 "bxor_i8",
    ADD_I16 = 81 "add_i16",
    SUB_I16 = 82 "sub_i16",
    MUL_I16 = 83 "mul_i16",
    DIV_I16 = 84 "div_i16",
    MOD_I16 = 85 "mod_i16",
    SHL_I16 = 86 "shl_i16",
    SHR_I16 = 87 "shr_i16",
    BAND_I16 = 88 "band_i16",
    BOR_I16 = 89 "bor_i16",
    BXOR_I16 = 90 "bxor_i16",
    ADD_I32 = 91 "add_i32",
    SUB_I32 = 92 "sub_i32",
    MUL_I32 = 93 "mul_i32",
    DIV_I32 = 94 "div_i32",
    MOD_I32 = 95 "mod_i32",
    SHL_I32 = 96 "shl_i32",
    SHR_I32 = 97 "shr_i32",
    BAND_I32 = 98 "band_i32",
    BOR_I32 = 99 "bor_i32",
    BXOR_I32 = 100 "bxor_i32",
    ADD_I64 = 101 "add_i64",
    SUB_I64 = 102 "sub_i64",
    MUL_I64 = 103 "mul_i64",
    DIV_I64 = 104 "div_i64",
    MOD_I64 = 105 "mod_i64",
    SHL_I64 = 106 "shl_i64",
    SHR_I64 = 107 "shr_i64",
    BAND_I64 = 108 "band_i64",
    BOR_I64 = 109 "bor_i64",
    BXOR_I64 = 110 "bxor_i64",
    ADD_U128 = 111 "add_u128",
    SUB_U128 = 112 "sub_u128",
    MUL_U128 = 113 "mul_u128",
    DIV_U128 = 114 "div_u128",
    MOD_U128 = 115 "mod_u128",
    SHL_U128 = 116 "shl_u128",
    SHR_U128 = 117 "shr_u128",
    BAND_U128 = 118 "band_u128",
    BOR_U128 = 119 "bor_u128",
    BXOR_U128 = 120 "bxor_u128",
    ADD_I128 = 121 "add_i128",
    SUB_I128 = 122 "sub_i128",
    MUL_I128 = 123 "mul_i128",
    DIV_I128 = 124 "div_i128",
    MOD_I128 = 125 "mod_i128",
    SHL_I128 = 126 "shl_i128",
    SHR_I128 = 127 "shr_i128",
    BAND_I128 = 128 "band_i128",
    BOR_I128 = 129 "bor_i128",
    BXOR_I128 = 130 "bxor_i128",
    ARR_REPEAT = 131 "arrRepeat",
    UNICODE_SCALAR = 132 "unicodeScalar",
    FLOAT_32 = 133 "float32",
    FLOAT_64 = 134 "float64",
    BITS_32 = 135 "bits32",
    BITS_64 = 136 "bits64",

}

impl Name {
    /// Explicit width/sign encoding of a finite integer primitive.
    pub fn integer_op(self) -> Option<(Name, u32, bool)> {
        let i = self.0.checked_sub(31)?;
        if i >= 100 {
            return None;
        }
        let base = [ADD, SUB, MUL, DIV, MOD, SHL32, SHR32, BAND, BOR, BXOR][(i % 10) as usize];
        if i >= 80 {
            Some((base, 128, i >= 90))
        } else {
            Some((base, [8, 16, 32, 64][((i / 10) % 4) as usize], i >= 40))
        }
    }
}

/// Decode only canonical finite-integer primitive names.
pub fn integer_op(name: &str) -> Option<(&str, u32, bool)> {
    let (op, ty) = name.split_once('_')?;
    if ![
        "add", "sub", "mul", "div", "mod", "shl", "shr", "band", "bor", "bxor",
    ]
    .contains(&op)
    {
        return None;
    }
    let signed = ty.starts_with('i');
    if !signed && !ty.starts_with('u') {
        return None;
    }
    let bits = match &ty[1..] {
        "8" => 8,
        "16" => 16,
        "32" => 32,
        "64" => 64,
        "128" => 128,
        _ => return None,
    };
    Some((op, bits, signed))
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
