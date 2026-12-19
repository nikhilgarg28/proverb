//! Closed reductions. Accept only a complete, side-effect-free function.
//! Erased facts are inputs. This pass never constructs or searches for proofs.
use Operand::{Read, U32};
use Stmt::{Assign, Block, Loop};
use Value::{Prim, Use};
use proverb_erase::*;

#[derive(Clone, Copy)]
pub(super) enum Input {
    Bytes(LocalId),
    Words(LocalId),
    Ramp(LocalId),
}

#[derive(Clone, Copy)]
pub(super) struct Sample {
    pub input: Input,
    // Either a byte load or a projection whose result fits in one byte.
    pub projection: Option<(Op, u32)>,
}

pub(super) struct Sad {
    pub left: Sample,
    pub right: Option<Sample>, // None compares successive samples.
    pub count: u64,
}

struct Match<'a> {
    p: &'a Program,
    f: &'a Function,
    // The only reassignments allowed are explicit counter and sum updates.
    used: Vec<LocalId>,
}

fn word(x: &Operand) -> Option<u64> {
    match x {
        Operand::Integer {
            bits: 64,
            signed: false,
            value: IntegerValue::Unsigned(n),
        } => (*n).try_into().ok(),
        _ => None,
    }
}
fn element(place: &Place, index: LocalId) -> Option<LocalId> {
    match (place.root, place.path.as_slice()) {
        (Root::Local(a), [Proj::Element(Index::Local(i))]) if *i == index => Some(a),
        _ => None,
    }
}

fn wrapping<'a>(p: &Program, value: &'a Value, op: Op) -> Option<(&'a Operand, &'a Operand)> {
    match value {
        Prim(actual, Overflow::Wrapping, x, y) if *actual == op => Some((x, y)),
        Value::Call(id, args) if proverb_codegen::wrapping_op(&p.functions[*id]) == Some(op) => {
            let [Arg::Value(x), Arg::Value(y)] = args.as_slice() else {
                return None;
            };
            Some((x, y))
        }
        _ => None,
    }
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
    fn stmt(&self, id: StmtId) -> &'a Stmt {
        &self.f.statements[id.0]
    }
    // Erasure splits continuations into nested blocks. Bound traversal even
    // on a shared statement DAG and ignore only runtime no-ops.
    fn flat(&self, id: StmtId) -> Option<Vec<&'a Stmt>> {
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
    fn counted(&mut self, stmt: &Stmt, i: LocalId) -> Option<(u64, Vec<&'a Stmt>)> {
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
        if index.as_local() != Some(i)
            || cond != flag
            || !matches!(self.flat(*no)?.as_slice(), [Stmt::Break(l)] if l == label)
        {
            return None;
        }
        self.fresh(flag)?;
        let mut ops = self.flat(*yes)?;
        let [
            ..,
            Assign(inc, Prim(Op::Add, Overflow::Proved, Read(src), one)),
            Assign(dst, Use(Read(next))),
            Stmt::Continue(l),
        ] = ops.as_slice()
        else {
            return None;
        };
        if l != label || src != index || dst != index || next != inc || word(one) != Some(1) {
            return None;
        }
        self.fresh(inc)?;
        ops.truncate(ops.len() - 3);
        Some((n, ops))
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
    fn sample(&self, v: &Value, i: LocalId, n: u64) -> Option<Sample> {
        let (src, projection) = match v {
            Value::Convert(Overflow::Wrapping | Overflow::Proved, Read(src), t)
                if self.p.types[t.0] == Type::U32 =>
            {
                (src, None)
            }
            Prim(Op::Shr, Overflow::Wrapping, Read(src), U32(k @ 24..=31)) => {
                (src, Some((Op::Shr, *k)))
            }
            Prim(Op::BitAnd, Overflow::Checked, Read(src), U32(k @ 0..=255)) => {
                (src, Some((Op::BitAnd, *k)))
            }
            _ => return None,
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
        let Prim(Op::Shr, Overflow::Wrapping, Read(base), U32(k @ 24..=31)) = projection else {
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
            projection: Some((Op::Shr, *k)),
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
        let branches = self.flat(*body)?;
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
            let branch = self.flat(arm)?;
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
            Loop(label, body),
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
        let fill = super::affine::recognize(self.p, self.f, *label, *body)?;
        let [(x, _), (y, _)] = fill.outputs.as_slice() else {
            return None;
        };
        if *x != self.fresh(a)?
            || *y != self.fresh(b)?
            || self.fresh(state)? != fill.state
            || self.fresh(index)? != fill.index
            || !fill.limit.is_multiple_of(super::affine::WIDTH as u64)
        {
            return None;
        }
        self.fresh(sum)?;
        let (n, ops) = self.counted(consumer, fill.index)?;
        if n != fill.limit {
            return None;
        }
        let [product @ .., Assign(t, add), Assign(dst, Use(Read(src)))] = ops.as_slice() else {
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
        Some(Dot { fill, seed })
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
        ) = (init, body.as_slice())
        {
            let (Read(a), Read(b)) = wrapping(self.p, mul, Op::Mul)? else {
                return None;
            };
            let (Read(acc), Read(v)) = wrapping(self.p, add, Op::Add)? else {
                return None;
            };
            if a != x
                || b != y
                || v != term
                || temp != src
                || acc != sum
                || dst != sum
                || limit < 256
                || !limit.is_multiple_of(128)
            {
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
        ] = body.as_slice()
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
                (self.producer(&ops, array, i, n)?, None, n)
            }
            _ => return None,
        };
        if count < 256
            || !count.is_multiple_of(64)
            || count > u32::MAX as u64
            || right.is_some_and(|r| r.projection.is_none() != left.projection.is_none())
        {
            return None;
        }
        Some(Reduction::Sad(Sad { left, right, count }))
    }
}

pub(super) struct Dot {
    pub fill: super::affine::Fill,
    pub seed: LocalId,
}

pub(super) enum Reduction {
    Dot(Dot),
    Sad(Sad),
    ByteProduct { x: LocalId, y: LocalId, count: u64 },
}

pub(super) fn recognize(p: &Program, f: &Function, bytes: bool) -> Option<Reduction> {
    if f.statements.len() > 128
        || f.params.len() > 3
        || p.types[f.result.0] != Type::U32
        || !f.statements.iter().any(|s| matches!(s, Loop(..)))
    {
        return None;
    }
    let m = Match {
        p,
        f,
        used: f.params.iter().map(|a| a.local).collect(),
    };
    let top = m.flat(f.body?)?;
    match top.as_slice() {
        [
            Assign(_, Value::ArrayRepeat(_)),
            Assign(_, Value::ArrayRepeat(_)),
            ..,
        ] => m.dot(&top).map(Reduction::Dot),
        _ if bytes => m.bytes(&top),
        _ => None,
    }
}
