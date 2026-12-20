//! Closed reductions. Accept only a complete, side-effect-free function.
//! Erased facts are inputs. This pass never constructs or searches for proofs.
mod threshold;
mod window;
use super::{
    Plan,
    facts::{Facts, Projection, element, word, wrapping},
};
use Operand::{Read, U32};
use Stmt::{Assign, Loop};
use Value::{Prim, Use};
use proverb_erase::*;
pub use threshold::{Stream, Threshold, ThresholdOp};
pub use window::{Diffusion, Window, WindowInput, WindowOp};

#[derive(Clone, Copy)]
pub enum Input {
    Bytes(LocalId),
    Words(LocalId),
    Ramp(LocalId),
}

#[derive(Clone, Copy)]
pub struct Sample {
    pub input: Input,
    // Either a byte load or a projection whose result fits in one byte.
    pub projection: Option<Projection>,
}

pub struct Sad {
    pub left: Sample,
    pub right: Option<Sample>, // None compares successive samples.
    pub count: u64,
}

struct Match<'a> {
    p: &'a Program,
    facts: &'a Facts<'a>,
    plan: &'a Plan,
    f: &'a Function,
    // The only reassignments allowed are explicit counter and sum updates.
    used: Vec<LocalId>,
}

impl<'a> Match<'a> {
    fn fresh(&mut self, place: &Place) -> Option<LocalId> {
        let id = place.as_local()?;
        if self.used.contains(&id) {
            return None;
        }
        self.used.push(id);
        Some(id)
    }
    fn ty(&self, id: LocalId) -> &Type {
        &self.p.types[self.f.locals[id.0].ty.0]
    }
    fn counted(&mut self, stmt: &Stmt, i: LocalId) -> Option<(u64, &'a [&'a Stmt])> {
        let info = self.facts.counted(stmt)?;
        if info.index != i {
            return None;
        }
        self.fresh(&Place::local(info.flag))?;
        self.fresh(&Place::local(info.increment))?;
        Some((info.limit, &info.ops))
    }
    fn array(&self, a: LocalId, n: u64) -> Option<&Type> {
        let Type::Array(t, len) = self.ty(a) else {
            return None;
        };
        (*len >= n).then(|| &self.p.types[t.0])
    }
    fn parameter(&self, id: LocalId, mode: Mode) -> Option<()> {
        self.f
            .params
            .iter()
            .any(|a| a.local == id && a.mode == mode)
            .then_some(())
    }
    // Erasure lowers a value-producing conditional to a one-shot loop.
    // Each arm must leave that exact loop with no intervening effects.
    fn arms(&self, flag: &Place, stmt: &Stmt) -> Option<(Vec<&'a Stmt>, Vec<&'a Stmt>)> {
        let Loop(label, body) = stmt else { return None };
        let branch = self.facts.flat(*body)?;
        let [Stmt::If(Read(cond), yes, no)] = branch.as_slice() else {
            return None;
        };
        if flag != cond {
            return None;
        }
        let arm = |id| {
            let mut ops = self.facts.flat(id)?;
            matches!(ops.pop()?,Stmt::Break(l) if l==label).then_some(ops)
        };
        Some((arm(*yes)?, arm(*no)?))
    }

    fn affine_input(
        &mut self,
        init: &[&Stmt],
        array: LocalId,
        i: LocalId,
        count: u64,
    ) -> Option<(StmtId, LocalId, u32)> {
        let [
            Assign(a, Value::ArrayRepeat(U32(_))),
            Assign(state, Use(Read(seed))),
            Assign(start, Use(z)),
            producer,
        ] = init
        else {
            return None;
        };
        let seed = seed.as_local()?;
        self.parameter(seed, Mode::Value)?;
        let producer = self.facts.counted(producer)?.id;
        let fill = self.plan.fill(producer)?;
        let [(out, shift)] = fill.outputs.as_slice() else {
            return None;
        };
        if self.fresh(a)? != array
            || *out != array
            || self.fresh(state)? != fill.state
            || start.as_local() != Some(i)
            || word(z)? != 0
            || fill.index != i
            || fill.limit != count
        {
            return None;
        }
        Some((producer, seed, *shift))
    }
    fn sample(&self, v: &Value, i: LocalId, n: u64) -> Option<Sample> {
        let (src, projection) = match v {
            Value::Convert(Overflow::Wrapping | Overflow::Proved, Read(src), t)
                if self.p.types[t.0] == Type::U32 =>
            {
                (src, None)
            }
            _ => {
                let (src, op) = Projection::byte(v)?;
                (src, Some(op))
            }
        };
        let id = element(src, i)?;
        self.parameter(id, Mode::Shared)?;
        let input = match (self.array(id, n)?, projection) {
            (
                Type::Integer {
                    bits: 8,
                    signed: false,
                },
                None,
            ) => Input::Bytes(id),
            (Type::U32, Some(_)) => Input::Words(id),
            _ => return None,
        };
        Some(Sample { input, projection })
    }
    fn producer(&mut self, ops: &[&Stmt], a: LocalId, i: LocalId, n: u64) -> Option<Sample> {
        let [
            prefix @ ..,
            Assign(old, Use(Read(at))),
            Assign(store, Use(Read(src))),
            Assign(discard, Use(Read(prev))),
        ] = ops
        else {
            return None;
        };
        if element(at, i)? != a || store != at || old != prev || self.array(a, n)? != &Type::U32 {
            return None;
        }
        self.fresh(old)?;
        self.fresh(discard)?;
        let [expr @ .., Assign(val, projection)] = prefix else {
            return None;
        };
        if val != src {
            return None;
        }
        self.fresh(val)?;
        if expr.is_empty() {
            return self.sample(projection, i, n);
        }
        // A strided source. XOR with a right shift of at least eight
        // cannot affect the high byte. Require the exact data flow.
        let [
            Assign(ix, Value::Convert(Overflow::Proved, Read(counter), t)),
            Assign(x, mul),
            rest @ ..,
        ] = expr
        else {
            return None;
        };
        let (Read(lhs), Read(rhs)) = wrapping(self.p, mul, Op::Mul)? else {
            return None;
        };
        let stride = rhs.as_local()?;
        self.parameter(stride, Mode::Value)?;
        if counter.as_local() != Some(i)
            || lhs != ix
            || self.p.types[t.0] != Type::U32
            || self.ty(stride) != &Type::U32
        {
            return None;
        }
        self.fresh(ix)?;
        self.fresh(x)?;
        let (base, op @ Projection::ShiftRight(_)) = Projection::byte(projection)? else {
            return None;
        };
        match rest {
            [] if base == x => (),
            [
                Assign(save, Use(Read(v))),
                Assign(shift, Prim(Op::Shr, Overflow::Wrapping, Read(w), U32(8..=31))),
                Assign(z, Prim(Op::BitXor, Overflow::Checked, Read(l), Read(r))),
            ] if v == x && w == x && save == l && shift == r && base == z => {
                self.fresh(save)?;
                self.fresh(shift)?;
                self.fresh(z)?;
            }
            _ => return None,
        }
        Some(Sample {
            input: Input::Ramp(stride),
            projection: Some(op),
        })
    }
    fn difference(&mut self, ops: &[&Stmt], sum: &Place) -> Option<()> {
        let [
            Assign(test, Prim(Op::Ge | Op::Gt, _, Read(a), Read(b))),
            Loop(l, body),
            Assign(tmp, add),
            Assign(dst, Use(Read(v))),
        ] = ops
        else {
            return None;
        };
        self.fresh(test)?;
        self.fresh(tmp)?;
        let branches = self.facts.flat(*body)?;
        let [Stmt::If(Read(cond), yes, no)] = branches.as_slice() else {
            return None;
        };
        let (Read(s), Read(d)) = wrapping(self.p, add, Op::Add)? else {
            return None;
        };
        if test != cond || s != sum || dst != sum || tmp != v {
            return None;
        }
        self.fresh(d)?;
        for (arm, x, y) in [(*yes, a, b), (*no, b, a)] {
            let branch = self.facts.flat(arm)?;
            let [Assign(out, sub), Stmt::Break(exit)] = branch.as_slice() else {
                return None;
            };
            let (Read(first), Read(second)) = (match sub {
                Prim(Op::Sub, Overflow::Proved, a, b) => (a, b),
                _ => wrapping(self.p, sub, Op::Sub)?,
            }) else {
                return None;
            };
            if out != d || first != x || second != y || exit != l {
                return None;
            }
        }
        Some(())
    }
    // A complete affine producer followed by a wrapping sum of pointwise
    // products. No array, counter, seed or temporary is live on return.
    fn dot(mut self, top: &[&Stmt]) -> Option<Dot> {
        let [
            Assign(a, Value::ArrayRepeat(U32(_))),
            Assign(b, Value::ArrayRepeat(U32(_))),
            Assign(state, Use(Read(seed))),
            Assign(index, Use(start)),
            producer @ Loop(..),
            Assign(sum, Use(U32(0))),
            Assign(reset, Use(zero)),
            consumer,
            tail @ ..,
        ] = top
        else {
            return None;
        };
        if index != reset || word(start)? != 0 || word(zero)? != 0 {
            return None;
        }
        let seed = seed.as_local()?;
        self.parameter(seed, Mode::Value)?;
        let producer = self.facts.counted(producer)?.id;
        let fill = self.plan.fill(producer)?;
        let [(x, _), (y, _)] = fill.outputs.as_slice() else {
            return None;
        };
        if *x != self.fresh(a)?
            || *y != self.fresh(b)?
            || self.fresh(state)? != fill.state
            || self.fresh(index)? != fill.index
        {
            return None;
        }
        self.fresh(sum)?;
        let (n, ops) = self.counted(consumer, fill.index)?;
        if n != fill.limit {
            return None;
        }
        let [product @ .., Assign(t, add), Assign(dst, Use(Read(src)))] = ops else {
            return None;
        };
        let (Read(acc), Read(term)) = wrapping(self.p, add, Op::Add)? else {
            return None;
        };
        if dst != sum || acc != sum || src != t {
            return None;
        }
        self.fresh(t)?;
        let [loads @ .., Assign(v, mul)] = product else {
            return None;
        };
        let (Read(left), Read(right)) = wrapping(self.p, mul, Op::Mul)? else {
            return None;
        };
        if term != v {
            return None;
        }
        self.fresh(v)?;
        let (first, second) = match loads {
            [] => (element(left, fill.index)?, element(right, fill.index)?),
            [Assign(tmp, Use(Read(at)))] if tmp == left => {
                self.fresh(tmp)?;
                (element(at, fill.index)?, element(right, fill.index)?)
            }
            [
                Assign(ia, Prim(Op::Add, Overflow::Proved, Read(i), za)),
                Assign(tmp, Use(Read(at))),
                Assign(ib, Prim(Op::Add, Overflow::Proved, Read(j), zb)),
            ] if i == index && j == index && word(za)? == 0 && word(zb)? == 0 && tmp == left => {
                self.fresh(tmp)?;
                (
                    element(at, self.fresh(ia)?)?,
                    element(right, self.fresh(ib)?)?,
                )
            }
            _ => return None,
        };
        if (first, second) != (*x, *y) && (first, second) != (*y, *x) {
            return None;
        }
        match tail {
            [Stmt::Return(Read(ret))] if ret == sum => (),
            [Assign(last, Use(Read(s))), Stmt::Return(Read(ret))] if s == sum && last == ret => {
                self.fresh(last)?;
            }
            _ => return None,
        }
        Some(Dot { producer, seed })
    }
    fn bytes(mut self, top: &[&Stmt]) -> Option<Reduction> {
        let [
            init @ ..,
            Assign(sum, Use(U32(0))),
            Assign(index, Use(zero)),
            consumer,
            Stmt::Return(Read(ret)),
        ] = top
        else {
            return None;
        };
        if ret != sum || word(zero)? != 0 {
            return None;
        }
        self.fresh(sum)?;
        let i = self.fresh(index)?;
        let (limit, body) = self.counted(consumer, i)?;
        if let (
            [],
            [
                Assign(x, l),
                Assign(y, r),
                Assign(term, mul),
                Assign(temp, add),
                Assign(dst, Use(Read(src))),
            ],
        ) = (init, body)
        {
            let (Read(a), Read(b)) = wrapping(self.p, mul, Op::Mul)? else {
                return None;
            };
            let (Read(acc), Read(v)) = wrapping(self.p, add, Op::Add)? else {
                return None;
            };
            if a != x || b != y || v != term || temp != src || acc != sum || dst != sum {
                return None;
            }
            for slot in [x, y, term, temp] {
                self.fresh(slot)?;
            }
            let Input::Bytes(x) = self.sample(l, i, limit)?.input else {
                return None;
            };
            let Input::Bytes(y) = self.sample(r, i, limit)?.input else {
                return None;
            };
            return Some(Reduction::ByteProduct { x, y, count: limit });
        }
        let [
            sources @ ..,
            cmp @ Assign(_, Prim(_, _, Read(a), Read(b))),
            branch,
            add,
            store,
        ] = body
        else {
            return None;
        };
        self.difference(&[cmp, branch, add, store], sum)?;
        let (left, right, count) = match (init, sources) {
            ([], [Assign(x, l), Assign(y, r)]) if x == a && y == b => {
                self.fresh(x)?;
                self.fresh(y)?;
                (
                    self.sample(l, i, limit)?,
                    Some(self.sample(r, i, limit)?),
                    limit,
                )
            }
            (
                [
                    Assign(data, Value::ArrayRepeat(U32(0))),
                    Assign(idx, Use(start)),
                    producer,
                ],
                [
                    Assign(x, Use(Read(first))),
                    Assign(inc, Prim(Op::Add, Overflow::Proved, Read(src), one)),
                    Assign(y, Use(Read(second))),
                ],
            ) if x == a
                && y == b
                && idx == index
                && word(start)? == 0
                && src == index
                && word(one)? == 1 =>
            {
                let array = self.fresh(data)?;
                self.fresh(x)?;
                self.fresh(y)?;
                let j = self.fresh(inc)?;
                let (n, ops) = self.counted(producer, i)?;
                if limit.checked_add(1)? != n
                    || element(first, i)? != array
                    || element(second, j)? != array
                {
                    return None;
                }
                (self.producer(ops, array, i, n)?, None, n)
            }
            _ => return None,
        };
        if count > u32::MAX as u64
            || right.is_some_and(|r| r.projection.is_none() != left.projection.is_none())
        {
            return None;
        }
        Some(Reduction::Sad(Sad { left, right, count }))
    }
}

pub struct Dot {
    pub producer: StmtId,
    pub seed: LocalId,
}

pub enum Reduction {
    Diffusion(Diffusion),
    Window(Window),
    Threshold(Threshold),
    Dot(Dot),
    Sad(Sad),
    ByteProduct { x: LocalId, y: LocalId, count: u64 },
}

pub(super) fn recognize(p: &Program, facts: &Facts, plan: &Plan) -> Option<Reduction> {
    let f = facts.f;
    if f.statements.len() > 192 || f.params.len() > 3 || p.types[f.result.0] != Type::U32 {
        return None;
    }
    let matcher = || Match {
        p,
        facts,
        plan,
        f,
        used: f.params.iter().map(|a| a.local).collect(),
    };
    let top = facts.flat(f.body?)?;
    // A two-buffer stencil contains five counted loops. Keep the
    // existing cost cap for all other reductions.
    if matches!(
        top.as_slice(),
        [
            Assign(_, Value::ArrayRepeat(_)),
            _,
            _,
            _,
            _,
            Assign(_, Value::ArrayRepeat(_)),
            ..
        ]
    ) {
        return matcher().diffusion(&top).map(Reduction::Diffusion);
    }
    if f.statements.len() > 128 {
        return None;
    }
    match top.as_slice() {
        [
            Assign(_, Value::ArrayRepeat(_)),
            Assign(_, Value::ArrayRepeat(_)),
            ..,
        ] => matcher().dot(&top).map(Reduction::Dot),
        _ => matcher()
            .threshold(&top)
            .map(Reduction::Threshold)
            .or_else(|| matcher().bytes(&top))
            .or_else(|| matcher().window(&top).map(Reduction::Window)),
    }
}
