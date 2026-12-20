//! A bounded sequence of complete pointwise maps. A stage can only
//! observe earlier stages through their initialized element at this index.
use super::facts::{Counted, Facts, element, word, wrapping};
use super::fuse::scalar;
use Operand::Read;
use Stmt::Assign;
use Value::{Prim, Use};
use proverb_erase::*;

pub(super) struct Map {
    pub array: LocalId,
    pub index: LocalId,
    pub private: Vec<LocalId>,
    pub steps: Vec<(LocalId, Value)>,
    pub output: LocalId,
    pub invariant: Vec<(LocalId, Value)>,
    pub storage: Vec<(LocalId, TypeId)>,
    pub stages: usize,
    pub readable: Vec<(LocalId, u64)>,
}

fn total(step: &Value) -> bool {
    matches!(
        step,
        Use(_)
            | Value::Count(..)
            | Value::Convert(Overflow::Wrapping | Overflow::Proved, ..)
            | Prim(Op::Add | Op::Sub | Op::Mul, Overflow::Proved, ..)
            | Prim(Op::BitAnd | Op::BitOr | Op::BitXor, ..)
            | Prim(
                Op::Add | Op::Sub | Op::Mul | Op::Shr | Op::Shl,
                Overflow::Wrapping,
                ..
            )
    )
}

// Both the subscripts and the scalar result types have been checked.
// A fixed read from a shared argument is invariant throughout this
// function because neither the maps nor the consumer can mutate it.
pub(super) fn shared(p: &Program, f: &Function, src: &Place) -> Option<(Index, u64)> {
    let (Root::Local(id), [Proj::Element(ix)]) = (src.root, &src.path[..]) else {
        return None;
    };
    let Type::Array(_, len) = p.types[f.locals[id.0].ty.0] else {
        return None;
    };
    f.params
        .iter()
        .any(|a| a.local == id && a.mode == Mode::Shared)
        .then_some((*ix, len))
}

struct Stage<'a> {
    p: &'a Program,
    f: &'a Function,
    index: LocalId,
    len: u64,
    inputs: &'a [(LocalId, LocalId)],
    locals: Vec<LocalId>,
    // Fields are snapshots of constants or immutable values in this
    // iteration. No whole-value use, address or dynamic projection.
    fields: Vec<(LocalId, Vec<Operand>)>,
}

impl Stage<'_> {
    // The total, straight-line producer read this element at every
    // index in 0..len. Record only that prefix, even if the input is
    // longer. A single constant read never establishes a readable range.
    fn fixed_read(&self, src: &Place, readable: &mut Vec<(LocalId, u64)>) -> Option<bool> {
        let Root::Local(input) = src.root else {
            return None;
        };
        match shared(self.p, self.f, src)? {
            (Index::Literal(k), n) if k < n => Some(true),
            (Index::Local(i), n) if i == self.index && self.len <= n => {
                if self.p.types[self.p.place_ty(self.f, src).0] == Type::U32
                    && !readable.contains(&(input, self.len))
                {
                    readable.push((input, self.len));
                }
                Some(false)
            }
            _ => None,
        }
    }

    fn operand(&self, x: &Operand) -> Option<Operand> {
        let Read(src) = x else { return Some(x.clone()) };
        if let Some(id) = src.as_local() {
            return (id == self.index
                || self.locals.contains(&id)
                || self.f.params.iter().any(|a| {
                    a.local == id
                        && a.mode == Mode::Value
                        && self.p.types[self.f.locals[id.0].ty.0] == Type::U32
                }))
            .then(|| x.clone());
        }
        let Root::Local(root) = src.root else {
            return None;
        };
        if let Some((_, fields)) = self.fields.iter().find(|(id, _)| *id == root) {
            let k = match src.path.as_slice() {
                [Proj::Field(k)] => *k,
                [Proj::Element(Index::Literal(k))] => (*k).try_into().ok()?,
                _ => return None,
            };
            return fields.get(k).cloned();
        }
        if let Some((_, output)) = self.inputs.iter().find(|(id, _)| *id == root) {
            return (element(src, self.index)? == root).then(|| Read(Place::local(*output)));
        }
        let (ix, len) = shared(self.p, self.f, src)?;
        match ix {
            Index::Local(i) if i == self.index && len >= self.len => Some(x.clone()),
            Index::Literal(k) if k < len => Some(x.clone()),
            _ => None,
        }
    }
}

pub(super) fn maps(
    p: &Program,
    facts: &Facts<'_>,
    prefix: &[&Stmt],
    index: LocalId,
    limit: u64,
) -> Option<Map> {
    let f = facts.f;
    if !matches!(prefix.len(), 3 | 6 | 9) {
        return None;
    }
    let mut taken: Vec<_> = f.params.iter().map(|a| a.local).collect();
    let mut reserve = |slot| {
        if taken.contains(&slot) {
            return None;
        }
        taken.push(slot);
        Some(slot)
    };
    reserve(index)?;
    let mut inputs = Vec::new();
    let mut readable = Vec::new();
    let mut storage = Vec::new();
    let mut steps = Vec::new();
    let mut invariant = Vec::new();
    let mut extent = None;
    for chunk in prefix.as_chunks::<3>().0 {
        let [
            Assign(a, Value::ArrayRepeat(Operand::U32(_))),
            Assign(i, Use(zero)),
            fill,
        ] = chunk
        else {
            return None;
        };
        let array = reserve(a.as_local()?)?;
        let Type::Array(t, n) = p.types[f.locals[array.0].ty.0] else {
            return None;
        };
        let producer = facts.counted(fill)?;
        if p.types[t.0] != Type::U32
            || n < 64
            || limit > n
            || *extent.get_or_insert(n) != n
            || n != producer.limit
            || producer.index != index
            || i.as_local()? != index
            || word(zero)? != 0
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
        if element(at, index)? != array
            || dst != at
            || prev != old
            || !(1..=8).contains(&expr.len())
        {
            return None;
        }
        for slot in [
            producer.flag,
            producer.increment,
            old.as_local()?,
            discard.as_local()?,
        ] {
            reserve(slot)?;
        }
        storage.push((array, t));
        let mut stage = Stage {
            p,
            f,
            index,
            len: n,
            inputs: &inputs,
            locals: Vec::new(),
            fields: Vec::new(),
        };
        for stmt in expr {
            let Assign(place, v) = stmt else { return None };
            let slot = reserve(place.as_local()?)?;
            if let Value::Struct(_, args) | Value::Array(args) = v {
                if !(1..=4).contains(&args.len())
                    || !args.iter().all(|x| match x {
                        Operand::U32(_) => true,
                        Read(place) => p.types[p.place_ty(f, place).0] == Type::U32,
                        _ => false,
                    })
                {
                    return None;
                }
                let fields = args
                    .iter()
                    .map(|x| stage.operand(x))
                    .collect::<Option<_>>()?;
                stage.fields.push((slot, fields));
                storage.push((slot, t));
                continue;
            }
            if p.types[f.locals[slot.0].ty.0] != Type::U32 {
                return None;
            }
            let mut fixed = true;
            let step = scalar(p, v, |x| {
                let x = stage.operand(x)?;
                if let Read(src) = &x {
                    fixed &= match src.as_local() {
                        Some(k) => k != index && !steps.iter().any(|(id, _)| *id == k),
                        None => stage.fixed_read(src, &mut readable)?,
                    };
                }
                Some(x)
            })?;
            if !total(&step) {
                return None;
            }
            if fixed {
                invariant.push((slot, step));
            } else {
                steps.push((slot, step));
            }
            stage.locals.push(slot);
        }
        let output = value.as_local()?;
        if !stage.locals.contains(&output) {
            return None;
        }
        inputs.push((array, output));
    }
    let &(array, output) = inputs.last()?;
    let private = taken.into_iter().skip(f.params.len() + 1).collect();
    Some(Map {
        array,
        index,
        private,
        steps,
        output,
        invariant,
        storage,
        stages: inputs.len(),
        readable,
    })
}

// Avoid multiplying producer work in nested loops or preempting the
// progression search plan. Branches also erase to single-entry loops,
// but only actual loops have a continue edge.
pub(super) fn nested_loop(f: &Function, top: &[&Stmt]) -> bool {
    f.statements.iter().any(|s| {
        matches!(s, Stmt::Continue(label)
            if !top.iter().any(|s| matches!(s, Stmt::Loop(l, _) if l == label)))
    })
}

// A materialized array can still skip its initial fill. The loop must
// visit 0..n in order, with exactly one write and no other access to this
// private array. The displaced element is the original repeat constant.
// Do not leave even a dead load of uninitialized storage in the IR.
pub(super) fn remove_repeat(p: &Program, facts: &Facts<'_>) -> Option<Function> {
    let f = facts.f;
    let top = facts.flat(f.body?)?;
    let [
        init @ Assign(a, Value::ArrayRepeat(Operand::U32(k))),
        Assign(i, Use(start)),
        fill,
        ..,
    ] = top.as_slice()
    else {
        return None;
    };
    if nested_loop(f, &top) {
        return None;
    }
    let array = a.as_local()?;
    let index = i.as_local()?;
    let Type::Array(t, n) = p.types[f.locals[array.0].ty.0] else {
        return None;
    };
    let c = facts.counted(fill)?;
    if p.types[t.0] != Type::U32
        || n < 64
        || n != c.limit
        || c.index != index
        || word(start)? != 0
        || f.params
            .iter()
            .any(|a| a.local == array || a.local == index || a.mode == Mode::Mutable)
    {
        return None;
    }
    let [
        expr @ ..,
        load @ Assign(old, Use(Read(src))),
        Assign(dst, Use(Read(value))),
        Assign(drop, Use(Read(prev))),
    ] = c.ops.as_slice()
    else {
        return None;
    };
    if element(src, index)? != array
        || dst != src
        || old != prev
        || old.as_local().is_none()
        || drop.as_local().is_none()
        || value.as_local().is_none()
    {
        return None;
    }
    for stmt in expr {
        let Assign(place, v) = stmt else { return None };
        if [index, array].contains(&place.as_local()?) {
            return None;
        }
        scalar(p, v, |x| {
            if let Read(src) = x {
                if src.root == Root::Local(array) {
                    return None;
                }
                if src.as_local().is_none() {
                    shared(p, f, src)?;
                }
            }
            Some(x.clone())
        })?;
    }
    let mut out = f.clone();
    let id = |stmt: &Stmt| f.statements.iter().position(|s| std::ptr::eq(s, stmt));
    out.statements[id(init)?] = Stmt::Block(vec![]);
    out.statements[id(load)?] = Assign(old.clone(), Use(Operand::U32(*k)));
    Some(out)
}

// The producer is removed, including its final counter and all its
// private storage. Never initialize a consumer from those dead slots.
pub(super) fn stable_seed(p: &Program, f: &Function, x: &Operand) -> bool {
    match x {
        Operand::U32(_) => true,
        Read(src) => {
            if let Some(id) = src.as_local() {
                return f
                    .params
                    .iter()
                    .any(|a| a.local == id && a.mode == Mode::Value)
                    && p.types[f.locals[id.0].ty.0] == Type::U32;
            }
            matches!(shared(p, f, src), Some((Index::Literal(k), n)) if k < n)
                && p.types[p.place_ty(f, src).0] == Type::U32
        }
        _ => false,
    }
}

// A closed update has no observer of the partial sum. In particular,
// neither the gather index nor the condition can depend on it, even via
// a temporary carried from the previous iteration.
fn closed_sum(
    p: &Program,
    facts: &Facts<'_>,
    c: &Counted<'_>,
    sum: &Place,
    array: LocalId,
) -> Option<()> {
    let mut available = vec![c.index];
    let mut ops = c.ops.clone();
    // Erasure represents a guarded update as a single-entry loop with
    // two breaks. Keep the branch, including its bounds check, in place.
    if let [prefix @ .., Stmt::Loop(label, body)] = c.ops.as_slice() {
        for stmt in prefix {
            let Assign(place, value) = stmt else {
                return None;
            };
            let id = place.as_local()?;
            if place == sum || available.contains(&id) {
                return None;
            }
            scalar(p, value, |x| {
                if let Read(src) = x {
                    let fresh = src.as_local().is_some_and(|id| available.contains(&id));
                    let indexed = matches!(shared(p, facts.f, src),
                        Some((Index::Local(i), _)) if available.contains(&i));
                    if !fresh && !indexed && !stable_seed(p, facts.f, x) {
                        return None;
                    }
                }
                Some(x.clone())
            })?;
            available.push(id);
        }
        let branch = facts.flat(*body)?;
        let [Stmt::If(Read(flag), yes, no)] = branch.as_slice() else {
            return None;
        };
        if !available.contains(&flag.as_local()?)
            || !matches!(facts.flat(*no)?.as_slice(), [Stmt::Break(l)] if l == label)
        {
            return None;
        }
        ops = facts.flat(*yes)?;
        if !matches!(ops.pop()?, Stmt::Break(l) if l == label) {
            return None;
        }
    }
    let [
        Assign(copy, Use(Read(acc))),
        Assign(tmp, add),
        Assign(dst, Use(Read(result))),
    ] = ops.as_slice()
    else {
        return None;
    };
    let (Read(lhs), Read(rhs)) = wrapping(p, add, Op::Add)? else {
        return None;
    };
    let [Proj::Element(Index::Local(at))] = rhs.path.as_slice() else {
        return None;
    };
    if copy.as_local().is_none()
        || tmp.as_local().is_none()
        || acc != sum
        || lhs != copy
        || !available.contains(at)
        || element(rhs, *at)? != array
        || tmp != result
        || dst != sum
    {
        return None;
    }
    Some(())
}

// Distributivity modulo 2^32 applies even if some iterations add
// nothing. Neither checked nor proved operations may be reassociated.
pub(super) fn take_factor(
    p: &Program,
    facts: &Facts<'_>,
    map: &mut Map,
    c: &Counted<'_>,
    sum: &Place,
) -> Option<u32> {
    let (id, step) = map.steps.last_mut()?;
    if *id != map.output {
        return None;
    }
    let Prim(Op::Mul, Overflow::Wrapping, x, Operand::U32(k)) = step else {
        return None;
    };
    closed_sum(p, facts, c, sum, map.array)?;
    let factor = *k;
    *step = Use(x.clone());
    Some(factor)
}
