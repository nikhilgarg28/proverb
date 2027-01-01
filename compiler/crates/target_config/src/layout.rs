//! How a run-time type is laid out (`mach.value`), on numbers: the size, the
//! alignment and the places of parts, in the order that they are written in.
//! The type checker and the core each walk their own types with it.

use crate::ScalarAlign;

/// `count * 2^log` bytes aligned to `2^log`. `pointer` says that a value is
/// one pointer and nothing else: an enum of it or nothing stores no tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub log: u32,
    pub count: u128,
    pub pointer: bool,
}

/// Parts being placed one after another, or one over another: the bytes used
/// so far, the exponent of the largest alignment, and whether they are one
/// pointer and nothing else.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parts {
    pub bytes: u128,
    pub log: u32,
    pub pointer: bool,
}

impl Layout {
    /// Of a type without bytes.
    pub const ZERO: Self = Self {
        log: 0,
        count: 0,
        pointer: false,
    };

    pub const fn size(self) -> u128 {
        self.count << self.log
    }

    pub const fn align(self) -> u128 {
        1 << self.log
    }

    pub const fn marked(self, pointer: bool) -> Self {
        Self { pointer, ..self }
    }
}

impl Parts {
    pub const NONE: Self = Self {
        bytes: 0,
        log: 0,
        pointer: false,
    };

    /// These parts and one of the layout `l` after them.
    pub const fn field(self, l: Layout) -> Self {
        Self {
            bytes: (units(self.bytes, l.log) + l.count) << l.log,
            log: if self.log > l.log { self.log } else { l.log },
            pointer: match (self.bytes, l.count) {
                (_, 0) => self.pointer,
                (0, _) => l.pointer,
                _ => false,
            },
        }
    }

    /// These parts and one of the layout `l` in the same place.
    pub fn variant(self, l: Layout) -> Self {
        Self {
            bytes: self.bytes.max(l.size()),
            log: self.log.max(l.log),
            pointer: false,
        }
    }
}

/// How many times `2^log` covers `bytes`.
const fn units(bytes: u128, log: u32) -> u128 {
    bytes.div_ceil(1 << log)
}

/// The largest size of a value where a pointer has `bits` bits.
pub const fn max_size(bits: u32) -> u128 {
    (1 << (bits - 1)) - 1
}

/// The rule for a target.
#[derive(Clone, Copy, Debug)]
pub struct Rule {
    pub pointer_bits: u32,
    pub scalars: ScalarAlign,
}

impl Rule {
    /// The empty layout where it is over the largest size.
    pub fn make(self, log: u32, count: u128) -> Layout {
        let max = max_size(self.pointer_bits);
        let fits = 1u128 << log <= max + 1 && count.checked_mul(1 << log).is_some_and(|n| n <= max);
        match fits {
            true => Layout {
                log,
                count,
                pointer: false,
            },
            false => Layout::ZERO,
        }
    }

    /// A value of `bits` aligned to `align` bytes, which divide its size
    /// ([`ScalarAlign::valid`]).
    fn scalar(self, bits: u32, align: u32) -> Layout {
        self.make(align.ilog2(), u128::from(bits / 8 / align))
    }

    pub fn bool(self) -> Layout {
        self.scalar(8, 1)
    }

    pub fn char(self) -> Layout {
        self.scalar(32, 4)
    }

    pub fn int(self, bits: u32) -> Layout {
        self.scalar(bits, self.scalars.int(bits))
    }

    pub fn float(self, bits: u32) -> Layout {
        self.scalar(bits, self.scalars.float(bits))
    }

    /// A `usize`, or a pointer to a function.
    pub fn word(self) -> Layout {
        self.scalar(self.pointer_bits, self.pointer_bits / 8)
    }

    /// The address of a value whose type says its size.
    pub fn pointer(self) -> Layout {
        self.word().marked(true)
    }

    /// The address of a slice or a text, and its length.
    pub fn slice(self) -> Layout {
        self.product([self.word(), self.word()])
    }

    pub fn array(self, l: Layout, n: u64) -> Layout {
        match l.count.checked_mul(u128::from(n)) {
            Some(0) | None => Layout::ZERO,
            Some(count) => self.make(l.log, count),
        }
    }

    /// A struct or a tuple of these fields.
    pub fn product(self, fields: impl IntoIterator<Item = Layout>) -> Layout {
        self.whole(fields.into_iter().fold(Parts::NONE, Parts::field))
    }

    /// A struct of the layout `l` declared with the alignment `n`
    /// (`layout.repr.align`).
    pub fn aligned(self, l: Layout, n: u64) -> Layout {
        let raised = crate::alignment(n).map_or(0, u64::ilog2);
        match l.count == 0 || raised <= l.log {
            true => l,
            false => self.make(raised, units(l.size(), raised)),
        }
    }

    pub fn whole(self, p: Parts) -> Layout {
        self.make(p.log, units(p.bytes, p.log)).marked(p.pointer)
    }

    /// The variants after a `u32` tag, at 4 rounded up to their alignment.
    pub fn tagged(self, p: Parts) -> Layout {
        if p.bytes == 0 {
            return self.scalar(32, 4);
        }
        let align = p.log.max(2);
        self.make(align, units((units(4, p.log) << p.log) + p.bytes, align))
    }

    /// An enum of two variants: the pointer alone where one variant is a
    /// pointer and the other has no bytes, which is stored as null.
    pub fn either(self, a: Layout, b: Layout) -> Layout {
        match ((a.count == 0, a.pointer), (b.count == 0, b.pointer)) {
            ((_, true), (true, _)) => a.marked(false),
            ((true, _), (_, true)) => b.marked(false),
            _ => self.tagged(Parts::NONE.variant(a).variant(b)),
        }
    }

    /// An enum of these variants, or a union, which stores no tag.
    pub fn sum(self, variants: &[Layout], union: bool) -> Layout {
        match variants {
            [a, b] if !union => self.either(*a, *b),
            _ => {
                let parts = variants.iter().copied().fold(Parts::NONE, Parts::variant);
                match union {
                    true => self.whole(parts),
                    false => self.tagged(parts),
                }
            }
        }
    }
}
