//! Forward a complete, pure array map into scalar reads of a later loop.
//! The consumer's computation, branches and checked operations stay in place.
//! No target instructions, new proof obligations or reassociation.
use super::facts::{Facts, element, word};
use Operand::Read;
use Stmt::Assign;
use Value::{Prim, Use};
use proverb_erase::*;

// This small grammar also serves as the exhaustive operand visitor. In
// particular, no pointer, borrow, opaque call or address can slip through.
fn scalar(
    p: &Program,
    v: &Value,
    mut read: impl FnMut(&Operand) -> Option<Operand>,
) -> Option<Value> {
    Some(match v {
        Use(x) => Use(read(x)?),
        Value::Count(k, x) => Value::Count(*k, read(x)?),
        Value::Convert(m, x, t) => Value::Convert(*m, read(x)?, *t),
        Prim(op, m, x, y) => Prim(*op, *m, read(x)?, read(y)?),
        Value::Call(id, args) => {
            let op = crate::wrapping_op(&p.functions[*id])?;
            let [Arg::Value(x), Arg::Value(y)] = args.as_slice() else {
                return None;
            };
            Prim(op, Overflow::Wrapping, read(x)?, read(y)?)
        }
        _ => return None,
    })
}

/// A complete alternative, subject to a separate cost decision. Keep
/// multi-read alternatives measurable even when ordinary builds decline.
pub struct Fusion {
    pub body: std::sync::Arc<Function>,
    pub reads: usize,
    pub steps: usize,
}

impl Fusion {
    pub fn selected(&self) -> Option<&std::sync::Arc<Function>> {
        // A second use may duplicate one cheap projection. Avoid turning
        // one materialized map into many independent computations.
        (self.reads == 1 || (self.steps == 1 && self.reads == 2)).then_some(&self.body)
    }
}

struct Map {
    array: LocalId,
    index: LocalId,
    private: Vec<LocalId>,
    steps: Vec<(LocalId, Value)>,
    output: LocalId,
}

pub(super) fn fuse(p: &Program, facts: &Facts<'_>) -> Option<Fusion> {
    let f = facts.f;
    if facts.loops.len() != 2
        || f.statements.len() > 128
        || f.locals.len() > 96
        || p.types[f.result.0] != Type::U32
    {
        return None;
    }
    let top = facts.flat(f.body?)?;
    let [
        Assign(a, Value::ArrayRepeat(Operand::U32(_))),
        Assign(i, Use(start)),
        fill,
        init @ Assign(sum, Use(Operand::U32(_))),
        reset @ Assign(j, Use(zero)),
        consumer,
        ret @ Stmt::Return(Read(result)),
    ] = top.as_slice()
    else {
        return None;
    };
    let array = a.as_local()?;
    let index = i.as_local()?;
    let Type::Array(t, n) = p.types[f.locals[array.0].ty.0] else {
        return None;
    };
    let producer = facts.counted(fill)?;
    let consume = facts.counted(consumer)?;
    if p.types[t.0] != Type::U32
        || n != producer.limit
        || n < 64
        || consume.limit > n
        || producer.index != index
        || consume.index != index
        || word(start)? != 0
        || i != j
        || word(zero)? != 0
        || result != sum
    {
        return None;
    }
    let [
        expr @ ..,
        Assign(old, Use(Read(at))),
        Assign(dst, Use(Read(value))),
        Assign(discard, Use(Read(prev))),
    ] = producer.ops.as_slice()
    else {
        return None;
    };
    if element(at, index)? != array || dst != at || prev != old || !(1..=8).contains(&expr.len()) {
        return None;
    }
    // Every producer slot is fresh, including the displaced element
    // discarded by an array store. Only the explicitly reset index and
    // accumulator may be live in the consumer.
    let mut taken: Vec<_> = f.params.iter().map(|a| a.local).collect();
    let mut reserve = |slot| {
        if taken.contains(&slot) {
            return None;
        }
        taken.push(slot);
        Some(slot)
    };
    for slot in [
        array,
        index,
        sum.as_local()?,
        producer.flag,
        producer.increment,
        old.as_local()?,
        discard.as_local()?,
    ] {
        reserve(slot)?;
    }
    let mut steps = Vec::new();
    for stmt in expr {
        let Assign(place, v) = stmt else { return None };
        let slot = reserve(place.as_local()?)?;
        if p.types[f.locals[slot.0].ty.0] != Type::U32 {
            return None;
        }
        let step = scalar(p, v, |x| {
            if let Read(src) = x {
                if let Some(id) = src.as_local() {
                    if id != index
                        && !steps.iter().any(|(k, _)| *k == id)
                        && !f.params.iter().any(|a| {
                            a.local == id
                                && a.mode == Mode::Value
                                && p.types[f.locals[id.0].ty.0] == Type::U32
                        })
                    {
                        return None;
                    }
                } else {
                    let id = element(src, index)?;
                    let Type::Array(_, len) = p.types[f.locals[id.0].ty.0] else {
                        return None;
                    };
                    if len < n
                        || !f
                            .params
                            .iter()
                            .any(|a| a.local == id && a.mode == Mode::Shared)
                    {
                        return None;
                    }
                }
            }
            Some(x.clone())
        })?;
        // Moving or skipping a possibly aborting operation is unsound.
        match step {
            Use(_)
            | Value::Count(..)
            | Value::Convert(Overflow::Wrapping | Overflow::Proved, ..)
            | Prim(Op::BitAnd | Op::BitOr | Op::BitXor, ..)
            | Prim(Op::Add | Op::Sub | Op::Mul | Op::Shr | Op::Shl, Overflow::Wrapping, ..) => (),
            _ => return None,
        }
        steps.push((slot, step));
    }
    let output = value.as_local()?;
    if !steps.iter().any(|(k, _)| *k == output) {
        return None;
    }
    let private = taken
        .into_iter()
        .skip(f.params.len())
        .filter(|&l| l != index && Some(l) != sum.as_local())
        .collect();
    let map = Map {
        array,
        index,
        private,
        steps,
        output,
    };
    let mut out = Function {
        name: f.name.clone(),
        linkage: f.linkage.clone(),
        params: f.params.clone(),
        result: f.result,
        locals: f.locals.clone(),
        statements: Vec::new(),
        body: None,
    };
    // Keep original parameter and consumer slots stable. No array storage
    // survives, even on a backend allocating a stack slot for every local.
    out.locals[array.0].ty = t;
    let mut b = Builder {
        p,
        f,
        map,
        out,
        work: 0,
    };
    let init = b.push((*init).clone());
    let reset = b.push((*reset).clone());
    let body = b.copy(consumer)?;
    let ret = b.push((*ret).clone());
    if b.work == 0 {
        return None;
    }
    b.out.body = Some(b.push(Stmt::Block(vec![init, reset, body, ret])));
    let steps = b.map.steps.len();
    Some(Fusion {
        body: std::sync::Arc::new(b.out),
        reads: b.work / steps,
        steps,
    })
}

struct Builder<'a> {
    p: &'a Program,
    f: &'a Function,
    map: Map,
    out: Function,
    work: usize,
}

impl<'a> Builder<'a> {
    fn push(&mut self, stmt: Stmt) -> StmtId {
        let id = StmtId(self.out.statements.len());
        self.out.statements.push(stmt);
        id
    }

    // Each original read already has a checked index into exactly n
    // initialized elements. Instantiate the map at that very same index.
    fn read(&mut self, x: &Operand, before: &mut Vec<StmtId>) -> Option<Operand> {
        let Read(src) = x else { return Some(x.clone()) };
        if let Some(id) = src.as_local() {
            return (!self.map.private.contains(&id)).then(|| x.clone());
        }
        let [Proj::Element(Index::Local(at))] = src.path.as_slice() else {
            return None;
        };
        if src.root != Root::Local(self.map.array)
            || self.map.private.contains(at)
            || self.f.locals[at.0].ty != self.f.locals[self.map.index.0].ty
        {
            return None;
        }
        self.work += self.map.steps.len();
        if self.work > 16 {
            return None;
        }
        // Use distinct temps even for two reads within the same statement.
        let mut slots = vec![(self.map.index, *at)];
        for i in 0..self.map.steps.len() {
            let (slot, v) = &self.map.steps[i];
            let step = scalar(self.p, v, |x| {
                let mut x = x.clone();
                if let Read(place) = &mut x {
                    if let Some(id) = place.as_local() {
                        if let Some((_, new)) = slots.iter().find(|(old, _)| *old == id) {
                            *place = Place::local(*new);
                        }
                    } else {
                        place.path[0] = Proj::Element(Index::Local(*at));
                    }
                }
                Some(x)
            })?;
            let new = LocalId(self.out.locals.len());
            self.out.locals.push(self.f.locals[slot.0].clone());
            slots.push((*slot, new));
            before.push(self.push(Assign(Place::local(new), step)));
        }
        let (_, value) = slots.iter().find(|(slot, _)| *slot == self.map.output)?;
        Some(Read(Place::local(*value)))
    }

    fn copy(&mut self, s: &'a Stmt) -> Option<StmtId> {
        let mut before = Vec::new();
        let stmt = match s {
            Stmt::Block(block) => Stmt::Block(
                block
                    .iter()
                    .map(|id| self.copy(&self.f.statements[id.0]))
                    .collect::<Option<_>>()?,
            ),
            Stmt::Loop(l, body) => Stmt::Loop(*l, self.copy(&self.f.statements[body.0])?),
            Stmt::If(cond, a, b) => Stmt::If(
                self.read(cond, &mut before)?,
                self.copy(&self.f.statements[a.0])?,
                self.copy(&self.f.statements[b.0])?,
            ),
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::End(_) => s.clone(),
            Assign(dst, v) => {
                let slot = dst.as_local()?;
                if self.map.private.contains(&slot) || self.f.params.iter().any(|a| a.local == slot)
                {
                    return None;
                }
                Assign(
                    dst.clone(),
                    scalar(self.p, v, |x| self.read(x, &mut before))?,
                )
            }
            _ => return None,
        };
        let id = self.push(stmt);
        if before.is_empty() {
            return Some(id);
        }
        before.push(id);
        Some(self.push(Stmt::Block(before)))
    }
}
