//! How a run-time type is laid out (`mach.value`), on numbers: the size, the
//! alignment and the places of parts, in the order that they are written in.
//! The type checker and the core each walk their own types with it.

use crate::ScalarAlign;

/// `count * 2^log` bytes aligned to `2^log`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub log: u32,
    pub count: u128,
    pub spare: Option<Spare>,
    /// Whether the type has no values (`layout.enum.absent`).
    pub never: bool,
}

/// The spare values of a type (`layout.spare`): a number of `bytes` bytes at
/// the offset `at` is from `first` to `last` in each value of the type, where
/// 0 follows the largest number. At least one number is left over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spare {
    pub at: u128,
    pub bytes: u32,
    pub first: u128,
    pub last: u128,
}

impl Spare {
    /// None where every number is a value.
    pub fn new(bytes: u32, first: u128, last: u128) -> Option<Self> {
        let spare = Self {
            at: 0,
            bytes,
            first,
            last,
        };
        (spare.count() > 0).then_some(spare)
    }

    /// The largest number.
    pub const fn max(self) -> u128 {
        u128::MAX >> (128 - 8 * self.bytes)
    }

    /// How many numbers are spare.
    pub const fn count(self) -> u128 {
        self.first.wrapping_sub(self.last).wrapping_sub(1) & self.max()
    }

    /// The first of `n` spare numbers in a row that stand for other values,
    /// and what is left. Which ones these are is rustc's choice
    /// (`Niche::reserve` of Rust 1.101), so an enum without a proof in it has the bytes
    /// that it has in Rust.
    fn take(self, n: u128) -> Option<(u128, Option<Self>)> {
        if n == 0 || n > self.count() {
            return None;
        }
        let (first, last, max) = (self.first, self.last, self.max());
        let before = first.wrapping_sub(n) & max;
        let after = last.wrapping_add(1) & max;
        // from 0, as a signed number
        let far = |x: u128| x.min((max - x).wrapping_add(1));
        let in_front = if n == 1 && (first, last) != (0, 1) {
            far(before) <= far(after)
        } else if first > last {
            false
        } else if first <= max - last {
            n <= first
        } else {
            let end = last.wrapping_add(n) & max;
            (1..=last).contains(&end)
        };
        let left = match in_front {
            true => Self::new(self.bytes, before, last),
            false => Self::new(self.bytes, first, last.wrapping_add(n) & max),
        };
        let left = left.map(|left| Self {
            at: self.at,
            ..left
        });
        Some((if in_front { before } else { after }, left))
    }
}

/// How a number in a struct compares with a bound in each value of the
/// struct (`core.check.spare`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Compare {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl Compare {
    /// What holds where this doesn't.
    pub fn opposite(self) -> Self {
        match self {
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
        }
    }

    /// The comparison with its sides exchanged.
    pub fn turned(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            c => c,
        }
    }
}

/// Where a bound is among the numbers of a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    /// Less than each of them.
    Below,
    /// So much more than the smallest.
    At(u128),
    /// More than each of them.
    Above,
}

/// The spare values of an integer of `bytes` bytes that meets these
/// conditions (`layout.spare.read`): the longest run of numbers that it
/// can't be, where the smallest number follows the largest. Of equally long ones it is the
/// one that starts with the smallest number. None where no number is left.
pub fn conditioned(bytes: u32, signed: bool, conditions: &[(Compare, Bound)]) -> Option<Spare> {
    let max = u128::MAX >> (128 - 8 * bytes);
    // the numbers that are left, as distances from the smallest one
    let (mut low, mut high, mut cuts) = (0, max, vec![]);
    for &(compare, bound) in conditions {
        use Compare::*;
        match (compare, bound) {
            (Lt | Le, Bound::Above) | (Gt | Ge, Bound::Below) => {}
            (Ne, Bound::Below | Bound::Above) => {}
            (_, Bound::Below | Bound::Above) => return None,
            (Lt, Bound::At(b)) => high = high.min(b.checked_sub(1)?),
            (Le, Bound::At(b)) => high = high.min(b),
            (Gt, Bound::At(b)) => low = low.max(b.checked_add(1)?),
            (Ge, Bound::At(b)) => low = low.max(b),
            (Eq, Bound::At(b)) => (low, high) = (low.max(b), high.min(b)),
            (Ne, Bound::At(b)) => cuts.push(b),
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    let mut runs = vec![];
    let mut next = Some(low);
    for cut in cuts.into_iter().filter(|cut| (low..=high).contains(cut)) {
        let from = next?;
        if from < cut {
            runs.push((from, cut - 1));
        }
        next = cut.checked_add(1);
    }
    runs.extend(next.filter(|from| *from <= high).map(|from| (from, high)));
    let (first, last) = (runs.first()?.0, runs.last()?.1);
    // each gap as its length, its first number, and the values around it
    let around = (
        first + (max - last),
        if last == max { 0 } else { last + 1 },
        last,
        first,
    );
    let between = (runs.windows(2)).map(|w| (w[1].0 - w[0].1 - 1, w[0].1 + 1, w[0].1, w[1].0));
    let (_, _, before, after) = between.fold(around, |best, gap| {
        let better = gap.0 > best.0 || (gap.0 == best.0 && gap.1 < best.1);
        if better { gap } else { best }
    });
    let smallest = if signed { max / 2 + 1 } else { 0 };
    let bits = |distance: u128| distance.wrapping_add(smallest) & max;
    Spare::new(bytes, bits(after), bits(before))
}

/// Parts being placed one after another, or one over another: the bytes used
/// so far, the exponent of the largest alignment, one more than that of the
/// first part with bytes (0 without one), the spare values of the part with the
/// most, and whether one has no values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parts {
    pub bytes: u128,
    pub log: u32,
    pub lead: u32,
    pub spare: Option<Spare>,
    pub never: bool,
}

/// How the value of an enum says which variant it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    /// At most one variant is there (`layout.enum.absent`), and it is `held`.
    None { held: Option<usize> },
    /// By a number of this many bytes at offset 0, the position of the variant.
    Stored { bytes: u32 },
    /// By a number of the variant `held` (`layout.enum.spare`). The variant `from`
    /// has the number `first` there, and the ones after it have the next ones.
    Spare {
        at: u128,
        bytes: u32,
        held: usize,
        from: usize,
        first: u128,
    },
}

/// An enum, where its tag is and where each variant has its fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Enum {
    pub layout: Layout,
    pub tag: Tag,
    pub fields: Vec<Vec<u128>>,
}

impl Layout {
    /// Of a type without bytes.
    pub const ZERO: Self = Self {
        log: 0,
        count: 0,
        spare: None,
        never: false,
    };

    /// Of a type without values, such as `!`.
    pub const NEVER: Self = Self {
        never: true,
        ..Self::ZERO
    };

    pub const fn size(self) -> u128 {
        self.count << self.log
    }

    pub const fn align(self) -> u128 {
        1 << self.log
    }

    /// The same bytes without spare values, as in a cell (`cell.bytes`) and in a
    /// union.
    pub const fn bare(self) -> Self {
        Self {
            spare: None,
            ..self
        }
    }
}

fn spares(spare: Option<Spare>) -> u128 {
    spare.map_or(0, Spare::count)
}

impl Parts {
    pub const NONE: Self = Self {
        bytes: 0,
        log: 0,
        lead: 0,
        spare: None,
        never: false,
    };

    /// Where a part of the layout `l` goes after these.
    pub const fn next(self, l: Layout) -> u128 {
        units(self.bytes, l.log) << l.log
    }

    /// These parts and one of the layout `l` after them.
    pub fn field(self, l: Layout) -> Self {
        let at = self.next(l);
        let spare = l.spare.map(|spare| Spare {
            at: at + spare.at,
            ..spare
        });
        Self {
            bytes: at + l.size(),
            log: self.log.max(l.log),
            lead: match self.lead {
                0 if l.count > 0 => l.log + 1,
                lead => lead,
            },
            spare: match spares(spare) > spares(self.spare) {
                true => spare,
                false => self.spare,
            },
            never: self.never || l.never,
        }
    }

    /// These parts and one of the layout `l` in the same place.
    pub fn variant(self, l: Layout) -> Self {
        Self {
            bytes: self.bytes.max(l.size()),
            log: self.log.max(l.log),
            lead: 0,
            spare: None,
            never: false,
        }
    }
}

/// The positions of the fields in the first or the last of the two orders in
/// which they are tried (`layout.order`), after a stored tag or without one.
fn sorted(fields: &[Layout], tag: bool, last: bool) -> Vec<usize> {
    let log = fields.iter().map(|l| l.log).max().unwrap_or(0);
    let most = (fields.iter().map(|l| spares(l.spare))).max().unwrap_or(0);
    let key = |&i: &usize| {
        let l = fields[i];
        let count = spares(l.spare);
        // the largest power of two that divides its size, or its alignment
        let grain = match l.count {
            0 => l.log,
            n => l.log + n.trailing_zeros(),
        };
        let grain = i64::from(match last {
            _ if most == 0 => grain,
            false => grain.min(log),
            true if count == most => l.log,
            true => grain,
        });
        // the second part is the count, upwards or downwards
        match (tag, last) {
            (true, _) => (grain, count, 0),
            (_, false) => (-grain, u128::MAX - count, l.spare.map_or(0, |s| s.at)),
            (_, true) => {
                let after = |s: Spare| u128::MAX - (l.size() - s.at - u128::from(s.bytes));
                (-grain, count, l.spare.map_or(0, after))
            }
        }
    };
    let mut all: Vec<_> = (0..fields.len()).collect();
    all.sort_by_key(key);
    all
}

/// Where fields lie: their parts as a whole, and the offset of each.
type Placed = (Parts, Vec<u128>);

/// The fields one after another in this order, after `start` bytes.
fn place_in(
    order: impl IntoIterator<Item = usize>,
    fields: &[Layout],
    start: u32,
    last: bool,
) -> Placed {
    let mut parts = Parts {
        bytes: start.into(),
        ..Parts::NONE
    };
    let mut at = vec![0; fields.len()];
    for i in order {
        let l = fields[i];
        at[i] = parts.next(l);
        let before = parts.spare;
        parts = parts.field(l);
        // of several fields with the most spare values, the last one
        if let (true, Some(s)) = (last, l.spare)
            && s.count() == spares(before)
        {
            parts.spare = Some(Spare {
                at: at[i] + s.at,
                ..s
            });
        }
    }
    (parts, at)
}

/// Where the fields of a struct with a fixed layout lie: as declared.
pub fn as_declared(fields: &[Layout], least: u32) -> Placed {
    let order = |last| place_in(0..fields.len(), fields, 0, last);
    better(fields, 0, least, order)
}

/// Where the fields of a struct, a tuple or a variant lie (`layout.order`),
/// after a tag of `tag` bytes or none. `least` is the exponent of the alignment
/// that the struct declares.
pub fn place(fields: &[Layout], tag: u32, least: u32) -> Placed {
    let order = |last| place_in(sorted(fields, tag > 0, last), fields, tag, last);
    better(fields, tag, least, order)
}

/// The first of the two orders, or the last one if it leaves more bytes on
/// one side of the spare values.
fn better(fields: &[Layout], tag: u32, least: u32, order: impl Fn(bool) -> Placed) -> Placed {
    let one = order(false);
    let (parts, _) = &one;
    let log = parts.log.max(least).max(tag.checked_ilog2().unwrap_or(0));
    if let (2.., Some(s)) = (fields.len(), parts.spare) {
        let tail = (units(parts.bytes, log) << log) - s.at - u128::from(s.bytes);
        if s.at > 0 && tail > 0 {
            let two = order(true);
            if two.0.spare.is_some_and(|t| t.at > s.at.max(tail)) {
                return two;
            }
        }
    }
    one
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
                ..Layout::ZERO
            },
            false => Layout::ZERO,
        }
    }

    /// The layout `l` with what is known of its values, unless it is empty.
    fn with(self, l: Layout, spare: Option<Spare>, never: bool) -> Layout {
        let spare = spare.filter(|_| l.count > 0);
        Layout { spare, never, ..l }
    }

    /// A value of `bits` aligned to `align` bytes, which divide its size
    /// ([`ScalarAlign::valid`]).
    fn scalar(self, bits: u32, align: u32) -> Layout {
        self.make(align.ilog2(), u128::from(bits / 8 / align))
    }

    pub fn bool(self) -> Layout {
        self.with(self.scalar(8, 1), Spare::new(1, 0, 1), false)
    }

    pub fn char(self) -> Layout {
        let spare = Spare::new(4, 0, u128::from(u32::from(char::MAX)));
        self.with(self.scalar(32, 4), spare, false)
    }

    pub fn int(self, bits: u32) -> Layout {
        self.scalar(bits, self.scalars.int(bits))
    }

    pub fn float(self, bits: u32) -> Layout {
        self.scalar(bits, self.scalars.float(bits))
    }

    /// A `usize`.
    pub fn word(self) -> Layout {
        self.scalar(self.pointer_bits, self.pointer_bits / 8)
    }

    /// The address of a value whose type says its size, or of a function. It
    /// is never null.
    pub fn pointer(self) -> Layout {
        let max = u128::MAX >> (128 - self.pointer_bits);
        self.with(
            self.word(),
            Spare::new(self.pointer_bits / 8, 1, max),
            false,
        )
    }

    /// The address of a slice or a text, and its length.
    pub fn slice(self) -> Layout {
        self.fixed(&[self.pointer(), self.word()], None)
    }

    pub fn array(self, l: Layout, n: u64) -> Layout {
        let whole = match l.count.checked_mul(u128::from(n)) {
            Some(0) | None => Layout::ZERO,
            Some(count) => self.make(l.log, count),
        };
        self.with(whole, l.spare, l.never && n > 0)
    }

    /// A struct or a tuple of these fields. A struct may declare an alignment
    /// (`layout.repr.align`).
    pub fn product(self, fields: &[Layout], align: Option<u64>) -> Layout {
        let least = align.and_then(crate::alignment).map_or(0, u64::ilog2);
        self.declared(place(fields, 0, least).0, align)
    }

    /// A struct with a fixed layout, as `repr(C)` gives it.
    pub fn fixed(self, fields: &[Layout], align: Option<u64>) -> Layout {
        let least = align.and_then(crate::alignment).map_or(0, u64::ilog2);
        self.declared(as_declared(fields, least).0, align)
    }

    fn declared(self, parts: Parts, align: Option<u64>) -> Layout {
        let whole = self.whole(parts);
        align.map_or(whole, |n| self.aligned(whole, n))
    }

    /// A struct of the layout `l` declared with the alignment `n`
    /// (`layout.repr.align`).
    pub fn aligned(self, l: Layout, n: u64) -> Layout {
        let raised = crate::alignment(n).map_or(0, u64::ilog2);
        match l.count == 0 || raised <= l.log {
            true => l,
            false => self.with(self.make(raised, units(l.size(), raised)), l.spare, l.never),
        }
    }

    pub fn whole(self, p: Parts) -> Layout {
        self.with(self.make(p.log, units(p.bytes, p.log)), p.spare, p.never)
    }

    /// A union of these variants, which stores no tag.
    pub fn union(self, variants: &[Layout]) -> Layout {
        self.whole(variants.iter().copied().fold(Parts::NONE, Parts::variant))
    }

    /// An enum whose variants have these fields (`layout.enum`).
    pub fn r#enum(self, variants: &[Vec<Layout>]) -> Enum {
        let absent = |v: &[Layout]| {
            v.iter().any(|l| l.never) && v.iter().all(|l| l.count == 0 && l.log == 0)
        };
        let present: Vec<_> = (0..variants.len())
            .filter(|&i| !absent(&variants[i]))
            .collect();
        // the largest size applies first to each variant by itself
        let whole: Vec<_> = (variants.iter())
            .map(|v| {
                let (parts, at) = place(v, 0, 0);
                let l = self.whole(parts);
                (l, at, l.count == 0 && parts.bytes > 0)
            })
            .collect();
        if let [] | [_] = present[..] {
            let layout = (present.first()).map_or(Layout::NEVER, |&i| whole[i].0);
            return Enum {
                layout,
                tag: Tag::None {
                    held: present.first().copied(),
                },
                fields: whole.into_iter().map(|(_, at, _)| at).collect(),
            };
        }
        let fields = |i: usize| match whole[i].2 {
            true => &[][..],
            false => &variants[i][..],
        };
        let made = |i: &usize| !variants[*i].iter().any(|l| l.never);
        let some: Vec<_> = (0..variants.len()).filter(made).collect();
        let never = some.is_empty();

        // with a tag
        let (low, high) = match some[..] {
            [low, .., high] => (low, high),
            [one] => (one, one),
            [] => (0, 0),
        };
        let bytes = match high {
            ..256 => 1,
            256..65536 => 2,
            _ => 4,
        };
        let placed: Vec<_> = (0..variants.len())
            .map(|i| place(fields(i), bytes, 0))
            .collect();
        let log = (placed.iter().map(|(p, _)| p.log)).fold(bytes.ilog2(), u32::max);
        let end = placed.iter().map(|(p, _)| p.bytes).max().unwrap_or(0);
        let first = (placed.iter())
            .filter_map(|(p, _)| p.lead.checked_sub(1))
            .min();
        let wide = first
            .filter(|&log| log <= 4 && self.scalars.int(8 << log) == 1 << log)
            .map_or(bytes, |log| bytes.max(1 << log));
        let tagged = self.with(
            self.make(log, units(end, log)),
            Spare::new(wide, low as u128, high as u128),
            never,
        );
        let tagged_size = units(end, log) << log;

        // or in the spare values of the largest variant
        let held = (0..variants.len())
            .max_by_key(|&i| whole[i].0.size())
            .expect("a variant");
        let others = || present.iter().copied().filter(|&i| i != held);
        let (from, to) = (others().next(), others().next_back());
        let from = from.expect("two variants are there");
        let n = (to.expect("two variants are there") - from + 1) as u128;
        let inside = || {
            let spare = whole[held].0.spare?;
            let (first, left) = spare.take(n)?;
            let log = whole.iter().map(|(l, ..)| l.log).max()?;
            let count = units(whole[held].0.size(), log);
            let size = count << log;
            let mut at: Vec<_> = (0..variants.len())
                .map(|i| place(fields(i), 0, 0).1)
                .collect();
            for (i, (l, ..)) in whole.iter().enumerate() {
                if i == held || l.size() <= spare.at {
                    continue;
                }
                let moved = units(spare.at + u128::from(spare.bytes), l.log) << l.log;
                if moved + l.size() > size {
                    return None;
                }
                at[i].iter_mut().for_each(|at| *at += moved);
            }
            let tag = Tag::Spare {
                at: spare.at,
                bytes: spare.bytes,
                held,
                from,
                first,
            };
            Some((self.with(self.make(log, count), left, never), size, tag, at))
        };
        match inside() {
            Some((layout, size, tag, fields))
                if size < tagged_size
                    || size == tagged_size && spares(layout.spare) > spares(tagged.spare) =>
            {
                Enum {
                    layout,
                    tag,
                    fields,
                }
            }
            _ => Enum {
                layout: tagged,
                tag: Tag::Stored { bytes: wide },
                fields: placed.into_iter().map(|(_, at)| at).collect(),
            },
        }
    }
}
