//! Bounded, read-only facts shared by loop transformations. Only the
//! canonical unit step carries a Core no-overflow obligation.
use Operand::Read;
use Stmt::{Assign, Block, Loop};
use Value::{Prim, Use};
use proverb_erase::*;

pub(super) fn word(x: &Operand) -> Option<u64> {
    match x {
        Operand::Integer {
            bits: 64,
            signed: false,
            value: IntegerValue::Unsigned(n),
        } => (*n).try_into().ok(),
        _ => None,
    }
}
pub(super) fn element(place: &Place, index: LocalId) -> Option<LocalId> {
    match (place.root, place.path.as_slice()) {
        (Root::Local(a), [Proj::Element(Index::Local(i))]) if *i == index => Some(a),
        _ => None,
    }
}

pub(super) fn wrapping<'a>(
    p: &Program,
    value: &'a Value,
    op: Op,
) -> Option<(&'a Operand, &'a Operand)> {
    match value {
        Prim(actual, Overflow::Wrapping, x, y) if *actual == op => Some((x, y)),
        Value::Call(id, args) if crate::wrapping_op(&p.functions[*id]) == Some(op) => {
            let [Arg::Value(x), Arg::Value(y)] = args.as_slice() else {
                return None;
            };
            Some((x, y))
        }
        _ => None,
    }
}

pub fn wrapping_constant(p: &Program, v: &Value, op: Op, source: &Place) -> Option<u32> {
    let (Read(src), Operand::U32(k)) = wrapping(p, v, op)? else {
        return None;
    };
    (src == source).then_some(*k)
}

// A header gives the branch condition only. Early returns or a
// noncanonical backedge prevent inferring an iteration count.
pub(super) struct Guard {
    pub index: LocalId,
    pub limit: u64,
    flag: LocalId,
    body: StmtId,
}

pub(super) struct Counted<'a> {
    pub id: StmtId,
    pub index: LocalId,
    pub flag: LocalId,
    pub increment: LocalId,
    pub limit: u64,
    pub ops: Vec<&'a Stmt>,
}

pub(super) struct Facts<'a> {
    pub f: &'a Function,
    pub loops: Vec<Counted<'a>>,
}

impl<'a> Facts<'a> {
    pub fn new(f: &'a Function) -> Option<Self> {
        let mut facts = Self {
            f,
            loops: Vec::new(),
        };
        let mut remaining = 16usize;
        for (pos, s) in f.statements.iter().enumerate() {
            if matches!(s, Loop(..)) {
                remaining = remaining.checked_sub(1)?;
                if let Some(info) = facts.inspect(StmtId(pos)) {
                    facts.loops.push(info);
                }
            }
        }
        Some(facts)
    }
    // Identify a statement by its arena slot, even when two statements
    // are structurally identical.
    pub fn counted(&self, s: &Stmt) -> Option<&Counted<'a>> {
        self.loops
            .iter()
            .find(|info| std::ptr::eq(self.stmt(info.id), s))
    }
    fn stmt(&self, id: StmtId) -> &'a Stmt {
        &self.f.statements[id.0]
    }
    // Erasure splits continuations into nested blocks. Bound traversal even
    // on a shared statement DAG and ignore only runtime no-ops.
    pub fn flat(&self, id: StmtId) -> Option<Vec<&'a Stmt>> {
        let mut work = vec![id];
        let mut result = Vec::new();
        let mut budget = 96usize;
        while let Some(id) = work.pop() {
            match self.stmt(id) {
                Block(children) => {
                    budget = budget.checked_sub(children.len())?;
                    work.extend(children.iter().rev().copied());
                }
                Stmt::End(_) => (),
                s => result.push(s),
            }
        }
        Some(result)
    }
    pub fn guard(&self, stmt: &Stmt) -> Option<Guard> {
        let Loop(label, body) = stmt else { return None };
        let head = self.flat(*body)?;
        let [
            Assign(flag, Prim(Op::Lt, _, Read(index), limit)),
            Stmt::If(Read(cond), yes, no),
        ] = head.as_slice()
        else {
            return None;
        };
        let n = word(limit)?;
        if cond != flag || !matches!(self.flat(*no)?.as_slice(), [Stmt::Break(l)] if l == label) {
            return None;
        }

        Some(Guard {
            index: index.as_local()?,
            limit: n,
            flag: flag.as_local()?,
            body: *yes,
        })
    }
    fn inspect(&self, id: StmtId) -> Option<Counted<'a>> {
        let stmt = self.stmt(id);
        let Loop(label, _) = stmt else { return None };
        let guard = self.guard(stmt)?;
        let mut ops = self.flat(guard.body)?;
        let [
            ..,
            Assign(inc, Prim(Op::Add, Overflow::Proved, Read(src), one)),
            Assign(dst, Use(Read(next))),
            Stmt::Continue(l),
        ] = ops.as_slice()
        else {
            return None;
        };
        if l != label
            || src.as_local()? != guard.index
            || dst != src
            || next != inc
            || word(one) != Some(1)
        {
            return None;
        }

        ops.truncate(ops.len() - 3);
        Some(Counted {
            id,
            index: guard.index,
            flag: guard.flag,
            increment: inc.as_local()?,
            limit: guard.limit,
            ops,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Projection {
    ShiftRight(u32),
    Mask(u32),
}
impl Projection {
    // A conservative unsigned upper bound. An oversized LLVM shift would
    // introduce poison, even when source shifts use wrapping semantics.
    fn upper(self, max: u32) -> Option<u32> {
        match self {
            Self::ShiftRight(k) => max.checked_shr(k),
            Self::Mask(k) => Some(max.min(k)),
        }
    }
    pub(super) fn byte(value: &Value) -> Option<(&Place, Self)> {
        let (src, op) = match value {
            Prim(Op::Shr, Overflow::Wrapping, Read(p), Operand::U32(k)) => {
                (p, Self::ShiftRight(*k))
            }
            Prim(Op::BitAnd, Overflow::Checked, Read(p), Operand::U32(k)) => (p, Self::Mask(*k)),
            _ => return None,
        };
        (op.upper(u32::MAX)? <= u8::MAX as u32).then_some((src, op))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projection_needs_a_byte_bound_and_a_defined_shift() {
        let accepts = |op, mode, k| {
            Projection::byte(&Prim(
                op,
                mode,
                Read(Place::local(LocalId(0))),
                Operand::U32(k),
            ))
            .is_some()
        };
        for k in [0, 23, 24, 25, 31, 32, 255, 256, u32::MAX] {
            assert_eq!(
                accepts(Op::Shr, Overflow::Wrapping, k),
                (24..32).contains(&k)
            );
            assert_eq!(accepts(Op::BitAnd, Overflow::Checked, k), k <= 255);
        }
        assert!(!accepts(Op::Shr, Overflow::Checked, 24));
        assert!(!accepts(Op::BitOr, Overflow::Checked, 1));
        assert_eq!(Projection::Mask(0xff00).upper(31), Some(31));
    }
}
