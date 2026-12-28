//! Common byte ranges of a union (layout.repr.common, Kernel.Common).
//! Ordinary bytes may straddle adjacent fields. A pointer contributes
//! exactly one starting offset for a read whose target is usize.
use super::{
    Len, Tm, Ty,
    kernel::{self as k, Kernel},
    layout,
    lookup::declared,
    terms::mk,
};
use proverb_store::terms::Store;

pub(super) const AT: &str = "foundation::mem::common_at";

#[derive(Clone, Default)]
struct Ranges {
    data: Vec<(u128, u128)>,
    words: Vec<u128>,
    tests: Vec<(u128, Test)>,
}

// Evaluate a repeated cell just once at the offset modulo its stride.
// A union containing a sparse cell needs both variants' conditions.
#[derive(Clone)]
enum Test {
    Repeat {
        stride: u128,
        bytes: u128,
        front: u128,
        back: u128,
        cell: Box<Ranges>,
    },
    Both(Box<Ranges>, Box<Ranges>),
}

impl Test {
    fn at(&self, st: &mut Store, n: u128, word: bool, o: Tm) -> Option<Tm> {
        match self {
            Self::Both(a, b) => {
                let p = a.readable(st, n, word, o)?;
                let q = b.readable(st, n, word, o)?;
                Some(k::and_prop(st, p, q))
            }
            Self::Repeat {
                stride,
                bytes,
                front,
                back,
                cell,
            } => {
                let end = bytes.checked_sub(n)?;
                let modulo = mk::c(st, "Nat.mod", &[]);
                let width = mk::nat(st, *stride);
                let pos = mk::apps(st, modulo, [o, width]);
                let within = cell.readable(st, n, word, pos);
                // A sparse cell has a gap. A read spanning two cells
                // can only use the suffix and the following prefix.
                let choice = if *front != 0 && *back != 0 && n <= front + back {
                    let start = mk::nat(st, stride - back);
                    let stop = mk::nat(st, stride + front - n);
                    let l = k::nat_le(st, start, pos);
                    let r = k::nat_le(st, pos, stop);
                    let seam = k::and_prop(st, l, r);
                    match within {
                        Some(p) => k::or_prop(st, p, seam),
                        None => seam,
                    }
                } else {
                    within?
                };
                let end = mk::nat(st, end);
                let bound = k::nat_le(st, o, end);
                Some(k::and_prop(st, bound, choice))
            }
        }
    }
}

impl Ranges {
    fn full(n: u128) -> Self {
        Self {
            data: vec![(0, n)],
            ..Self::default()
        }
    }

    fn add(&mut self, child: &Self, off: u128) {
        for &(start, end) in &child.data {
            if let Some((_, last)) = self.data.last_mut()
                && *last == off + start
            {
                *last = off + end;
            } else {
                self.data.push((off + start, off + end));
            }
        }
        self.words.extend(child.words.iter().map(|p| off + p));
        self.tests
            .extend(child.tests.iter().map(|(p, t)| (off + p, t.clone())));
    }

    fn covers(&self, off: u128, word: u128) -> bool {
        self.words.contains(&off) || self.data.iter().any(|&(a, b)| a <= off && off + word <= b)
    }

    fn meet(&self, other: &Self, word: u128) -> Self {
        let mut result = Self::default();
        let mut j = 0;
        for &(a, b) in &self.data {
            while j < other.data.len() && other.data[j].1 <= a {
                j += 1;
            }
            for &(l, r) in &other.data[j..] {
                if l >= b {
                    break;
                }
                result.data.push((l.max(a), r.min(b)));
            }
        }
        for &pos in self.words.iter().chain(&other.words) {
            if self.covers(pos, word) && other.covers(pos, word) && !result.words.contains(&pos) {
                result.words.push(pos);
            }
        }
        if !self.tests.is_empty() || !other.tests.is_empty() {
            result.tests.push((
                0,
                Test::Both(Box::new(self.clone()), Box::new(other.clone())),
            ));
        }
        result
    }

    fn repeat_sparse(self, stride: u128, bytes: u128) -> Self {
        let front = match self.data.first() {
            Some((0, end)) => *end,
            _ => 0,
        };
        let back = match self.data.last() {
            Some((start, end)) if *end == stride => stride - start,
            _ => 0,
        };
        // Adjacent fields can join the two outer ends of an array.
        let mut result = Self::default();
        if front > 0 {
            result.data.push((0, front));
        }
        if back > 0 {
            result.data.push((bytes - back, bytes));
        }
        result.tests.push((
            0,
            Test::Repeat {
                stride,
                bytes,
                front,
                back,
                cell: Box::new(self),
            },
        ));
        result
    }
}

struct Context<'a, 'p> {
    k: &'a Kernel<'p>,
    st: &'a mut Store,
    module: Option<&'a str>,
}

impl Context<'_, '_> {
    fn dimensions(&mut self, t: &Ty) -> Option<(u128, u128)> {
        layout::dimensions(&mut self.k.layout_declarations(self.st), t)
    }
    fn fields(&mut self, fields: impl IntoIterator<Item = Ty>) -> Option<Ranges> {
        let mut result = Ranges::default();
        let mut start = 0_u128;
        for field in fields {
            let (size, align) = self.dimensions(&field)?;
            start = start.next_multiple_of(align);
            result.add(&self.ranges(&field)?, start);
            start += size;
        }
        Some(result)
    }

    fn ranges(&mut self, t: &Ty) -> Option<Ranges> {
        let t = self.k.norm_ty(self.st, t);
        let (bytes, _) = self.dimensions(&t)?;
        if bytes == 0 {
            return Some(Ranges::default());
        }
        match &t {
            Ty::Int { .. } | Ty::Float { .. } | Ty::Bool | Ty::Char => Some(Ranges::full(bytes)),
            Ty::Ptr { .. } => Some(Ranges {
                words: vec![0],
                ..Ranges::default()
            }),
            Ty::Named { name, args, .. }
                if name == "foundation::option::Option"
                    && matches!(args.as_slice(), [Ty::Ptr { .. }]) =>
            {
                Some(Ranges {
                    words: vec![0],
                    ..Ranges::default()
                })
            }
            Ty::Array {
                elem,
                len: Len::Lit { n },
            } => {
                let (stride, _) = self.dimensions(elem)?;
                let child = self.ranges(elem)?;
                if child.data == [(0, stride)] {
                    return Some(Ranges::full(bytes));
                }
                let mut result = Ranges::default();
                let spans = child.data.len() + child.words.len();
                if *n == 1 {
                    return Some(child);
                }
                if !child.tests.is_empty() || u128::from(*n) * spans as u128 > 1024 {
                    return Some(child.repeat_sparse(stride, bytes));
                }
                if spans == 0 {
                    return Some(result);
                }
                for i in 0..*n {
                    result.add(&child, u128::from(i) * stride);
                }
                Some(result)
            }
            Ty::Named { name, .. } => {
                if let Some(d) = declared(&self.k.program.structs, name) {
                    if !d.fixed_layout || !self.k.destructible(&t, self.module) {
                        return Some(Ranges::default());
                    }
                    let fs = self.k.fields_of(self.st, &t)?;
                    return self.fields(fs.into_iter().map(|(_, t)| t));
                }
                let d = declared(&self.k.program.enums, name)?;
                if let Some(tag) = &d.tag {
                    return Some(Ranges::full(self.dimensions(tag)?.0));
                }
                if !d.union || !d.fixed_layout {
                    return Some(Ranges::default());
                }
                let mut variants = self.k.union(self.st, &t)?.into_iter();
                let mut result = self.fields(variants.next()?.1)?;
                for (_, ts) in variants {
                    result = result.meet(&self.fields(ts)?, u128::from(self.k.usize() / 8));
                }
                Some(result)
            }
            _ => Some(Ranges::default()),
        }
    }
}

pub(super) fn at(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    u: &Ty,
    b: &Ty,
    o: Tm,
) -> Option<Tm> {
    let Ty::Named { name, .. } = u else {
        return None;
    };
    let d = declared(&k.program.enums, name)?;
    if !d.union || !d.fixed_layout {
        return None;
    }
    let mut ctx = Context { k, st, module };
    let (n, _) = ctx.dimensions(b)?;
    if n == 0 {
        return Some(mk::c(st, "True", &[]));
    }
    let s = ctx.ranges(u)?;
    let word = matches!(
        b,
        Ty::Int {
            size: true,
            signed: false,
            ..
        }
    );
    s.readable(st, n, word, o)
}

impl Ranges {
    fn readable(&self, st: &mut Store, n: u128, word: bool, o: Tm) -> Option<Tm> {
        let nat = mk::c(st, "Nat", &[]);
        let mut choices = vec![];
        for &(l, r) in &self.data {
            if l + n > r {
                continue;
            }
            let a = mk::nat(st, l);
            if l + n == r {
                choices.push(k::eq(st, nat, o, a));
                continue;
            }
            let end = mk::nat(st, r - n);
            let limit = k::nat_le(st, o, end);
            choices.push(if l == 0 {
                limit
            } else {
                let start = k::nat_le(st, a, o);
                k::and_prop(st, start, limit)
            });
        }
        if word {
            for &off in &self.words {
                let p = mk::nat(st, off);
                choices.push(k::eq(st, nat, o, p));
            }
        }
        for (off, test) in &self.tests {
            if *off == 0 {
                choices.extend(test.at(st, n, word, o));
            } else {
                let sub = mk::c(st, "Nat.sub", &[]);
                let a = mk::nat(st, *off);
                let relative = mk::apps(st, sub, [o, a]);
                if let Some(p) = test.at(st, n, word, relative) {
                    let valid = k::nat_le(st, a, o);
                    choices.push(k::and_prop(st, valid, p));
                }
            }
        }
        choices.into_iter().reduce(|a, b| k::or_prop(st, a, b))
    }
}

#[cfg(test)]
mod tests {
    use super::Ranges;

    #[test]
    fn only_an_entire_word_survives_the_meet_with_a_pointer() {
        let address = Ranges {
            words: vec![0],
            ..Ranges::default()
        };
        let mut far = Ranges::default();
        far.add(&address, 0);
        far.add(&Ranges::full(8), 8);
        far.add(&Ranges::full(8), 16);
        let near = Ranges::full(24);
        for common in [near.meet(&far, 8), far.meet(&near, 8)] {
            assert_eq!(common.data, [(8, 24)]);
            assert_eq!(common.words, [0]);
            assert!(common.meet(&Ranges::full(7), 8).words.is_empty());
            assert!(common.meet(&address, 8).data.is_empty());
        }
    }

    #[test]
    fn contiguous_fields_join_but_a_gap_is_not_data() {
        let mut record = Ranges::full(2);
        record.add(&Ranges::full(2), 2);
        record.add(&Ranges::full(4), 8);
        assert_eq!(record.meet(&Ranges::full(10), 8).data, [(0, 4), (8, 10)]);
        let word = Ranges {
            words: vec![0],
            ..Ranges::default()
        };
        assert!(word.meet(&record, 8).words.is_empty());
    }
}
