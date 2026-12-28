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

#[derive(Default)]
struct Ranges {
    data: Vec<(u128, u128)>,
    words: Vec<u128>,
}

impl Ranges {
    fn full(n: u128) -> Self {
        Self {
            data: vec![(0, n)],
            words: vec![],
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
                data: vec![],
            }),
            Ty::Named { name, args, .. }
                if name == "foundation::option::Option"
                    && matches!(args.as_slice(), [Ty::Ptr { .. }]) =>
            {
                Some(Ranges {
                    words: vec![0],
                    data: vec![],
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
                if spans == 0 {
                    return Some(result);
                }
                if u128::from(*n) * spans as u128 > 1024 {
                    return None;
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
    let nat = mk::c(st, "Nat", &[]);
    let mut choices = vec![];
    for (l, r) in s.data {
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
    if matches!(
        b,
        Ty::Int {
            size: true,
            signed: false,
            ..
        }
    ) {
        for off in s.words {
            let p = mk::nat(st, off);
            choices.push(k::eq(st, nat, o, p));
        }
    }
    choices.into_iter().reduce(|a, b| k::or_prop(st, a, b))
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
