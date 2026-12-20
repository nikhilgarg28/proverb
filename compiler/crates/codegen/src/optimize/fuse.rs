//! Forward a complete, pure array map into scalar reads of a later loop.
//! The consumer's computation, branches and checked operations stay in place.
//! Only a closed modular sum permits moving a common constant factor.
use super::facts::{Facts, word};
use super::pipeline::{self, Map};
use Operand::Read;
use Stmt::Assign;
use Value::{Prim, Use};
use proverb_erase::*;

// This small grammar also serves as the exhaustive operand visitor. In
// particular, no pointer, borrow, opaque call or address can slip through.
pub(super) fn scalar(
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
    pub distance: usize,
    pub stages: usize,
    pub promoted: usize,
    pub hoisted: usize,
    pub(super) readable: Vec<(LocalId, u64)>,
}

impl Fusion {
    pub fn selected(&self) -> Option<&std::sync::Arc<Function>> {
        // Longer carried dependencies and wider windows can prevent
        // vectorization. Keep them measurable without selecting them.
        (self.reads == 1
            || (self.reads == 2 && (self.steps == 1 || (1..=2).contains(&self.distance))))
        .then_some(&self.body)
    }
}

pub(super) fn fuse(p: &Program, facts: &Facts<'_>) -> Option<Fusion> {
    let f = facts.f;
    if !(1..=4).contains(&facts.loops.len())
        || f.statements.len() > 192
        || f.locals.len() > 96
        || p.types[f.result.0] != Type::U32
    {
        return None;
    }
    let top = facts.flat(f.body?)?;
    // Only the producers require complete traversal. An early exit in
    // the final loop may put its increment inside the fallthrough arm.
    let mut loops = top
        .iter()
        .enumerate()
        .rev()
        .filter_map(|(i, s)| matches!(s, Stmt::Loop(..)).then_some(i));
    let boundary = loops.next()?;
    let (prefix, rest) = top[..boundary].split_at(loops.next()? + 1);
    let [seeds @ .., reset @ Assign(j, Use(zero))] = rest else {
        return None;
    };
    let [consumer, finish @ .., ret @ Stmt::Return(_)] = &top[boundary..] else {
        return None;
    };
    let index = j.as_local()?;
    let consume = facts.counted(consumer);
    let (counter, limit) = if let Some(c) = consume {
        (c.index, c.limit)
    } else {
        let guard = facts.guard(consumer)?;
        (guard.index, guard.limit)
    };
    if counter != index
        || word(zero)? != 0
        || pipeline::nested_loop(f, &top)
        || seeds.len() > 8
        || finish.len() > 16
        || !finish.iter().all(|s| matches!(s, Assign(..)))
    {
        return None;
    }
    let mut map = pipeline::maps(p, facts, prefix, index, limit)?;
    for s in seeds {
        let Assign(dst, Use(x)) = s else { return None };
        if dst.as_local()? == index || !pipeline::stable_seed(p, f, x) {
            return None;
        }
    }
    // Distributivity still requires a *single* closed sum. In particular
    // no finalization or early return can observe the unscaled accumulator.
    let factor = match (consume, seeds, finish, *ret) {
        (Some(consume), [Assign(sum, Use(seed))], [], Stmt::Return(Read(result)))
            if result == sum =>
        {
            let id = sum.as_local()?;
            if map.private.contains(&id) || f.params.iter().any(|a| a.local == id) {
                return None;
            }
            pipeline::take_factor(p, facts, &mut map, consume, sum).map(|k| (k, sum, seed))
        }
        _ => None,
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
    for &(slot, ty) in &map.storage {
        out.locals[slot.0].ty = ty;
    }
    let hoisted = map.invariant.len();
    let cost = map.steps.len() + hoisted;
    let Type::Array(_, n) = p.types[f.locals[map.array.0].ty.0] else {
        return None;
    };
    let window = consume
        .and_then(|c| super::rolling::Window::recognize(p, c, map.array, n))
        .filter(|w| cost > 1 || w.reads > 2);
    let window = window.filter(|w| map.steps.len() * (w.distance + 1) <= 48);
    let distance = window.as_ref().map_or(0, |w| w.distance);
    let mut b = Builder {
        p,
        f,
        map,
        out,
        reads: 0,
        window,
        history: Vec::new(),
    };
    // Keep a nonconstant seed in its own slot at the original point of
    // evaluation. The accumulator starts at zero only for a factored sum.
    let mut top = Vec::new();
    let restore = if let Some((k, sum, seed)) = factor {
        let mut value = seed.clone();
        if matches!(seed, Read(_)) {
            let saved = LocalId(b.out.locals.len());
            b.out.locals.push(f.locals[sum.as_local()?.0].clone());
            top.push(b.push(Assign(Place::local(saved), Use(seed.clone()))));
            value = Read(Place::local(saved));
        }
        top.push(b.push(Assign(sum.clone(), Use(Operand::U32(0)))));
        Some((k, sum, value))
    } else {
        for s in seeds {
            top.push(b.copy(s)?);
        }
        None
    };
    // The original producer was nonempty. These total steps depend
    // only on immutable arguments, literals and earlier invariants.
    for (slot, step) in std::mem::take(&mut b.map.invariant) {
        top.push(b.push(Assign(Place::local(slot), step)));
    }
    // Preload exactly the first d mapped elements. Reuse the dead producer
    // counter for these literal indices, then restore the original reset.
    for k in 0..distance {
        let at = Operand::Integer {
            bits: 64,
            signed: false,
            value: IntegerValue::Unsigned(k as u128),
        };
        top.push(b.push(Assign(Place::local(index), Use(at))));
        let value = b.evaluate(index, &mut top)?;
        b.history.push(value);
    }
    top.push(b.push((*reset).clone()));
    top.push(b.copy(consumer)?);
    if let Some((k, sum, restore)) = restore {
        let mut update = |op, constant| {
            top.push(b.push(Assign(
                sum.clone(),
                Prim(op, Overflow::Wrapping, Read(sum.clone()), constant),
            )));
        };
        update(Op::Mul, Operand::U32(k));
        if restore != Operand::U32(0) {
            update(Op::Add, restore);
        }
    }
    // Finalization can consume scalar results, never the discarded
    // array or rolling history. Use the same exhaustive operand visitor.
    let reads = b.reads;
    for s in finish.iter().chain([ret]) {
        top.push(b.copy(s)?);
    }
    if b.reads != reads || b.reads == 0 || (distance != 0 && b.history.len() != distance + 1) {
        return None;
    }
    b.out.body = Some(b.push(Stmt::Block(top)));
    let steps = cost;
    Some(Fusion {
        body: std::sync::Arc::new(b.out),
        reads: b.reads,
        stages: b.map.stages,
        readable: b.map.readable,
        promoted: b.map.storage.len() - b.map.stages,
        hoisted,
        distance,
        steps,
    })
}

struct Builder<'a> {
    p: &'a Program,
    f: &'a Function,
    map: Map,
    out: Function,
    reads: usize,
    window: Option<super::rolling::Window>,
    history: Vec<LocalId>,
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
        // Keep unrelated shared reads exactly where they were. A gather
        // can compute its checked subscript from another input array.
        if let Some((index, _)) = pipeline::shared(self.p, self.f, src) {
            if matches!(index, Index::Local(i) if self.map.private.contains(&i)) {
                return None;
            }
            return Some(x.clone());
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
        self.reads += 1;
        if let Some(w) = &self.window {
            let k = w.offset(*at)?;
            // Only the furthest value is missing, at its first use. All
            // following uses, including repeated reads, see the same value.
            if k == self.history.len() && k == w.distance {
                let next = self.evaluate(*at, before)?;
                self.history.push(next);
            }
            return Some(Read(Place::local(*self.history.get(k)?)));
        }
        if self.reads * self.map.steps.len() > 16 {
            return None;
        }
        Some(Read(Place::local(self.evaluate(*at, before)?)))
    }

    fn evaluate(&mut self, at: LocalId, before: &mut Vec<StmtId>) -> Option<LocalId> {
        // Use distinct temps even for two reads within the same statement.
        let mut slots = vec![(self.map.index, at)];
        for i in 0..self.map.steps.len() {
            let (slot, v) = &self.map.steps[i];
            let step = scalar(self.p, v, |x| {
                let mut x = x.clone();
                if let Read(place) = &mut x {
                    if let Some(id) = place.as_local() {
                        if let Some((_, new)) = slots.iter().find(|(old, _)| *old == id) {
                            *place = Place::local(*new);
                        }
                    } else if matches!(place.path[0], Proj::Element(Index::Local(_))) {
                        place.path[0] = Proj::Element(Index::Local(at));
                    }
                }
                Some(x)
            })?;
            let new = LocalId(self.out.locals.len());
            self.out.locals.push(self.f.locals[slot.0].clone());
            slots.push((*slot, new));
            before.push(self.push(Assign(Place::local(new), step)));
        }
        // An invariant output already lives in its private preheader slot.
        Some(
            slots
                .iter()
                .find(|(slot, _)| *slot == self.map.output)
                .map_or(self.map.output, |(_, slot)| *slot),
        )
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
            Stmt::Continue(_) => {
                // Low to high so every source is read before it is replaced.
                for j in 1..self.history.len() {
                    let dst = Place::local(self.history[j - 1]);
                    let src = Place::local(self.history[j]);
                    before.push(self.push(Assign(dst, Use(Read(src)))));
                }
                s.clone()
            }
            Stmt::Break(_) | Stmt::End(_) => s.clone(),
            Stmt::Return(x) => Stmt::Return(self.read(x, &mut before)?),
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
