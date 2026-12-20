//! Closed, read-only scans over a checked prefix of a fixed byte array.
//! Follow one iteration over disjoint byte intervals. Only the index and
//! optional count survive a backedge. Never iterate over the input length.
use super::facts::{Facts, element, wrapping_constant};
use Operand::Read;
use Stmt::*;
use Value::{Prim, Use};
use proverb_erase::*;

pub struct Scan {
    pub input: LocalId,
    pub length: LocalId,
    pub count: bool,
    pub predicate: Predicate,
}
pub enum Predicate {
    Ranges(Vec<ByteRange>),
    Different(LocalId),
}

/// Inclusive interval after setting one optional bit in the input.
pub struct ByteRange {
    pub set: u8,
    pub lo: u8,
    pub hi: u8,
}

// If both endpoints differ by the same bit, and the interval
// stays inside a single run with that bit clear, setting it maps
// exactly these two intervals to the upper one.
fn merge(mut ranges: Vec<(u8, u8)>) -> Vec<ByteRange> {
    let mut result = Vec::with_capacity(ranges.len());
    while let Some((lo, hi)) = ranges.pop() {
        let mut set = 0;
        if let Some(i) = ranges.iter().position(|&(a, b)| {
            let bit = a ^ lo;
            bit.is_power_of_two() && bit == b ^ hi && (a ^ b) < bit
        }) {
            set = ranges.remove(i).0 ^ lo;
        }
        result.push(ByteRange { set, lo, hi });
    }
    result
}

#[derive(Clone, Copy, PartialEq)]
enum Slot {
    Unknown,
    Index,
    Offset,
    Byte,
    Count,
    Increment,
    Next,
    Test(bool),
}

struct Step<'a> {
    p: &'a Program,
    f: &'a Function,
    label: usize,
    body: StmtId,
    index: LocalId,
    count: Option<LocalId>,
    input: LocalId,
    extent: u64,
}

fn array(p: &Program, f: &Function, id: LocalId) -> Option<u64> {
    let Type::Array(t, n) = p.types[f.locals[id.0].ty.0] else {
        return None;
    };
    (p.types[t.0] == super::bounded::BYTE
        && f.params
            .iter()
            .any(|a| a.local == id && a.mode != Mode::Value))
    .then_some(n)
}

impl Step<'_> {
    // A comparison against k can only change at k and k+1. Stop the
    // current interval before either boundary, including on skipped arms.
    fn run(
        &self,
        lo: u16,
        equal: bool,
        other: &mut Option<LocalId>,
        fuel: &mut usize,
    ) -> Option<(u16, bool)> {
        use Slot::*;
        let mut end = 256;
        let mut slots = [Unknown; 64];
        slots[self.index.0] = Index;
        if let Some(sum) = self.count {
            slots[sum.0] = Count
        }
        let mut work = vec![self.body];
        let mut exits = vec![];
        while let Some(id) = work.pop() {
            *fuel = fuel.checked_sub(1)?;
            match &self.f.statements[id.0] {
                Block(children) if children.len() <= 64 => {
                    work.extend(children.iter().rev().copied())
                }
                Loop(label, b) if *label != self.label => {
                    exits.push((*label, work.len()));
                    work.push(*b);
                }
                Break(l) => {
                    let (label, size) = exits.pop()?;
                    if *l != label || size > work.len() {
                        return None;
                    }
                    work.truncate(size);
                }
                End(l) => slots[l.0] = Unknown,
                If(Read(c), t, e) => {
                    let Test(b) = slots[c.as_local()?.0] else {
                        return None;
                    };
                    work.push(if b { *t } else { *e });
                }
                Return(Read(i)) if self.count.is_none() && slots[i.as_local()?.0] == Index => {
                    return Some((end, true));
                }
                Continue(l) if *l == self.label && slots[self.index.0] == Next => {
                    return Some((
                        end,
                        match self.count.map(|s| slots[s.0]) {
                            Some(Increment) => true,
                            None | Some(Count) => false,
                            _ => return None,
                        },
                    ));
                }
                Assign(dst, v) => {
                    let d = dst.as_local()?;
                    if self.f.params.iter().any(|a| a.local == d) {
                        return None;
                    }
                    let value = match v {
                        Use(Operand::Bool(b)) => Test(*b),
                        Use(Read(s)) if s.as_local().is_some() => slots[s.as_local()?.0],
                        Use(Read(s)) if element(s, self.offset(&slots)?)? == self.input => Byte,
                        Value::Convert(Overflow::Wrapping, Read(i), t)
                            if slots[i.as_local()?.0] == Index
                                && matches!(
                                    self.p.types[t.0],
                                    Type::Integer {
                                        bits: 64,
                                        signed: false
                                    }
                                ) =>
                        {
                            Offset
                        }
                        Prim(Op::Add, Overflow::Proved, Read(i), Operand::U32(1))
                            if slots[i.as_local()?.0] == Index =>
                        {
                            Next
                        }
                        Prim(
                            op,
                            _,
                            Read(s),
                            Operand::Integer {
                                bits: 8,
                                signed: false,
                                value: IntegerValue::Unsigned(k),
                            },
                        ) if slots[s.as_local()?.0] == Byte => {
                            let k = u16::try_from(*k).ok()?;
                            if k > 255 {
                                return None;
                            }
                            if lo <= k {
                                end = end.min(if lo == k { k + 1 } else { k })
                            }
                            Test(match op {
                                Op::Eq => lo == k,
                                Op::Ne => lo != k,
                                Op::Ge => lo >= k,
                                Op::Le => lo <= k,
                                Op::Lt => lo < k,
                                Op::Gt => lo > k,
                                _ => return None,
                            })
                        }
                        Prim(Op::Ne, _, Read(s), Read(rhs))
                            if slots[s.as_local()?.0] == Byte && self.count.is_none() =>
                        {
                            let b = element(rhs, self.offset(&slots)?)?;
                            if array(self.p, self.f, b)? < self.extent
                                || other.is_some_and(|x| x != b)
                            {
                                return None;
                            }
                            *other = Some(b);
                            Test(!equal)
                        }
                        _ if self.count.is_some_and(|s| {
                            slots[s.0] == Count
                                && wrapping_constant(self.p, v, Op::Add, &Place::local(s))
                                    == Some(1)
                        }) =>
                        {
                            Increment
                        }
                        _ => return None,
                    };
                    slots[d.0] = value;
                }
                _ => return None,
            }
            // Nested Loop is a one-shot join only if its body breaks
            // explicitly. A fallthrough would restart its body.
            if exits.last().is_some_and(|&(_, size)| work.len() <= size) {
                return None;
            }
        }
        None
    }
    fn offset(&self, slots: &[Slot]) -> Option<LocalId> {
        slots.iter().position(|s| *s == Slot::Offset).map(LocalId)
    }
}

pub(super) fn recognize(p: &Program, facts: &Facts<'_>) -> Option<Scan> {
    let f = facts.f;
    if !f.linkage.is_internal()
        || f.locals.len() > 64
        || f.statements.len() > 192
        || p.types[f.result.0] != Type::U32
        || !f.statements.iter().any(|s| matches!(s, Order { .. }))
    {
        return None;
    }
    let top = facts.flat(f.body?)?;
    let [
        Order {
            bits: 32,
            left: Bound::Local(n),
            strict,
            right: Bound::Literal(bound),
        },
        Assign(i, Use(Operand::U32(0))),
        rest @ ..,
    ] = top.as_slice()
    else {
        return None;
    };
    let length = *n;
    let extent = bound.checked_sub(u64::from(*strict))?;
    let index = i.as_local()?;
    let (count, rest) = match rest {
        [Assign(sum, Use(Operand::U32(0))), tail @ ..] => (Some(sum.as_local()?), tail),
        _ => (None, rest),
    };
    let [Loop(label, body), Return(Read(result))] = rest else {
        return None;
    };
    if result.as_local()? != count.unwrap_or(length)
        || count == Some(index)
        || !f
            .params
            .iter()
            .any(|a| a.local == length && a.mode == Mode::Value)
        || f.params
            .iter()
            .any(|a| a.local == index || Some(a.local) == count)
    {
        return None;
    }
    let head = facts.flat(*body)?;
    let [
        Assign(flag, Prim(Op::Lt, _, Read(iv), Read(limit))),
        If(Read(test), yes, no),
    ] = head.as_slice()
    else {
        return None;
    };
    let flag_id = flag.as_local()?;
    if flag != test
        || iv != i
        || limit.as_local()? != length
        || f.params.iter().any(|a| a.local == flag_id)
        || !matches!(facts.flat(*no)?.as_slice(),[Break(l)] if l==label)
    {
        return None;
    }
    let step = facts.flat(*yes)?;
    let [Assign(_, Value::Convert(..)), Assign(_, Use(Read(src))), ..] = step.as_slice() else {
        return None;
    };
    let Root::Local(input) = src.root else {
        return None;
    };
    if extent > array(p, f, input)? {
        return None;
    }
    let step = Step {
        p,
        f,
        label: *label,
        body: *yes,
        index,
        count,
        input,
        extent,
    };
    let mut fuel = 2048;
    let mut ranges: Vec<(u8, u8)> = vec![];
    let mut other = None;
    let mut lo = 0;
    let predicate = loop {
        let (end, hit) = step.run(lo, false, &mut other, &mut fuel)?;
        if let Some(b) = other {
            if lo != 0
                || end != 256
                || !hit
                || step.run(0, true, &mut other, &mut fuel)? != (256, false)
            {
                return None;
            }
            break Predicate::Different(b);
        }
        if hit {
            if let Some((_, last)) = ranges
                .last_mut()
                .filter(|(_, last)| u16::from(*last) + 1 == lo)
            {
                *last = (end - 1) as u8;
            } else {
                ranges.push((lo as u8, (end - 1) as u8));
            }
        }
        if end == 256 {
            if ranges.is_empty() || ranges.len() > 8 {
                return None;
            }
            break Predicate::Ranges(merge(ranges));
        }
        lo = end;
    };
    Some(Scan {
        input,
        length,
        count: count.is_some(),
        predicate,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn paired_ranges_preserve_all_bytes() {
        for ranges in [
            vec![(65, 90), (97, 122)],
            vec![
                (44, 44),
                (58, 58),
                (91, 91),
                (93, 93),
                (123, 123),
                (125, 125),
            ],
            vec![(1, 3), (5, 8), (10, 11), (14, 15)],
            vec![(0, 0), (128, 128), (255, 255)],
        ] {
            let folded = merge(ranges.clone());
            assert!(folded.len() < ranges.len());
            for byte in 0..=255 {
                assert_eq!(
                    ranges.iter().any(|&(l, h)| (l..=h).contains(&byte)),
                    folded
                        .iter()
                        .any(|r| (r.lo..=r.hi).contains(&(byte | r.set)))
                );
            }
        }
    }
}
