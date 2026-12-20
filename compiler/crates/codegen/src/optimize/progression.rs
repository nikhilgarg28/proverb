//! Replace a lower or upper bound on a private arithmetic progression by
//! its rank. Match the complete binary search, including both midpoint
//! idioms and the bounds guard. Keep the caller's query computation intact.
use super::facts::{Facts, element, word, wrapping};
use Operand::{Read, U32};
use Stmt::{Assign, Break, Loop};
use Value::{Prim, Use};
use proverb_erase::*;

struct Progression {
    array: LocalId,
    len: u32,
    step: Operand,
    min: u32,
    max: u32,
}

fn progression(p: &Program, facts: &Facts<'_>, prefix: &[&Stmt]) -> Option<Progression> {
    let [
        Assign(a, Value::ArrayRepeat(U32(_))),
        Assign(i, Use(start)),
        setup @ ..,
        fill,
    ] = prefix
    else {
        return None;
    };
    let array = a.as_local()?;
    let c = facts.counted(fill)?;
    let Type::Array(t, len) = p.types[facts.f.locals[array.0].ty.0] else {
        return None;
    };
    if word(start)? != 0
        || i.as_local()? != c.index
        || p.types[t.0] != Type::U32
        || len != c.limit
        // Even the wrapping (left + right) midpoint must fit a 32-bit word.
        || !(2..=1 << 31).contains(&len)
    {
        return None;
    }
    let [
        Assign(cast, Value::Convert(Overflow::Proved, Read(index), _)),
        Assign(product, mul),
        Assign(old, Use(Read(src))),
        Assign(dst, Use(Read(value))),
        Assign(discard, Use(Read(prev))),
    ] = c.ops.as_slice()
    else {
        return None;
    };
    let (Read(x), step) = wrapping(p, mul, Op::Mul)? else {
        return None;
    };
    if index != i
        || cast != x
        || product != value
        || old != prev
        || dst != src
        || element(src, c.index)? != array
        || old == product
        || [cast, product, old, discard]
            .iter()
            .any(|v| v.as_local().is_none())
    {
        return None;
    }
    let (min, max) = match (step, setup) {
        (U32(d), []) => (*d, *d),
        (
            Read(s),
            [
                Assign(r, Prim(Op::Mod, Overflow::Proved, _, U32(m))),
                Assign(dst, Prim(Op::Add, Overflow::Proved, Read(x), U32(k))),
            ],
        ) if s == dst && x == r && r.as_local().is_some() && s.as_local().is_some() => {
            (*k, k.checked_add(m.checked_sub(1)?)?)
        }
        _ => return None,
    };
    let len = len as u32;
    if min == 0 || len.checked_mul(max).is_none() {
        return None;
    }
    Some(Progression {
        array,
        len,
        step: step.clone(),
        min,
        max,
    })
}

fn split<'a>(
    facts: &Facts<'a>,
    stmt: &Stmt,
    condition: &Place,
) -> Option<(Vec<&'a Stmt>, Vec<&'a Stmt>)> {
    let Loop(label, body) = stmt else { return None };
    let branch = facts.flat(*body)?;
    let [Stmt::If(Read(flag), yes, no)] = branch.as_slice() else {
        return None;
    };
    if flag != condition {
        return None;
    }
    let arm = |id| {
        let mut ops = facts.flat(id)?;
        matches!(ops.pop()?, Break(l) if l==label).then_some(ops)
    };
    Some((arm(*yes)?, arm(*no)?))
}

fn midpoint(p: &Program, ops: &[&Stmt], left: &Place, right: &Place, mid: &Place) -> Option<()> {
    let add = |v, a, b| matches!(wrapping(p,v,Op::Add),Some((Read(x),Read(y))) if x==a && y==b);
    match ops {
        [
            Assign(tmp, v),
            Assign(m, Prim(Op::Shr, Overflow::Wrapping, Read(sum), U32(1))),
        ] if add(v, left, right) && tmp == sum && m == mid => Some(()),
        [
            Assign(copy, Use(Read(lo))),
            Assign(d, Prim(Op::Sub, Overflow::Proved, Read(hi), Read(start))),
            Assign(h, Prim(Op::Shr, Overflow::Wrapping, Read(diff), U32(1))),
            Assign(m, v),
        ] if lo == left
            && hi == right
            && start == left
            && diff == d
            && m == mid
            && add(v, copy, h) =>
        {
            Some(())
        }
        _ => None,
    }
}

struct Search {
    left: LocalId,
    right: LocalId,
    key: LocalId,
    upper: bool,
}

fn search(
    p: &Program,
    facts: &Facts<'_>,
    table: &Progression,
    stmt: &Stmt,
    left: &Place,
    right: &Place,
) -> Option<Search> {
    let Loop(label, body) = stmt else { return None };
    let head = facts.flat(*body)?;
    let [
        Assign(flag, Prim(Op::Lt, _, Read(a), Read(b))),
        Stmt::If(Read(cond), yes, no),
    ] = head.as_slice()
    else {
        return None;
    };
    if flag != cond
        || a != left
        || b != right
        || !matches!(facts.flat(*no)?.as_slice(),[Break(l)] if l==label)
    {
        return None;
    }
    let ops = facts.flat(*yes)?;
    let [
        calc @ ..,
        Assign(check, Prim(Op::Lt, _, Read(mid), bound)),
        branch,
        Stmt::Continue(l),
    ] = ops.as_slice()
    else {
        return None;
    };
    if l != label || word(bound)? != table.len as u64 {
        return None;
    }
    midpoint(p, calc, left, right, mid)?;
    let (then, otherwise) = split(facts, branch, check)?;
    if !otherwise.is_empty() {
        return None;
    }
    let (key, at, upper, decision, test) = match then.as_slice() {
        [Assign(test, Prim(Op::Lt, _, Read(at), Read(key))), decision] => {
            (key, at, false, *decision, test)
        }
        [
            Assign(copy, Use(Read(key))),
            Assign(test, Prim(Op::Lt, _, Read(x), Read(at))),
            decision,
        ] if copy == x => (key, at, true, *decision, test),
        _ => return None,
    };
    if element(at, mid.as_local()?)? != table.array {
        return None;
    }
    let (mut advance, mut shrink) = split(facts, decision, test)?;
    if upper {
        std::mem::swap(&mut advance, &mut shrink)
    }
    let [
        Assign(next, Prim(Op::Add, Overflow::Proved, Read(m), one)),
        Assign(lo, Use(Read(result))),
    ] = advance.as_slice()
    else {
        return None;
    };
    let [Assign(hi, Use(Read(other)))] = shrink.as_slice() else {
        return None;
    };
    if word(one)? != 1 || m != mid || next != result || lo != left || hi != right || other != mid {
        return None;
    }
    Some(Search {
        left: left.as_local()?,
        right: right.as_local()?,
        key: key.as_local()?,
        upper,
    })
}

// Nonempty statements have unique parents. Reuse the search subtree's
// slots in increasing order, so all new children precede their parents.
fn slots(f: &Function, site: StmtId, table: &Progression, s: &Search) -> Option<Vec<StmtId>> {
    let mut todo = vec![site];
    let mut inside = vec![false; f.statements.len()];
    let mut writes = Vec::new();
    while let Some(id) = todo.pop() {
        if matches!(&f.statements[id.0], Stmt::Block(ids) if ids.is_empty()) {
            continue;
        }
        inside[id.0] = true;
        match &f.statements[id.0] {
            Stmt::Block(ids) => todo.extend(ids),
            Loop(_, body) => todo.push(*body),
            Stmt::If(_, a, b) => todo.extend([a, b]),
            Assign(dst, _) => {
                let id = dst.as_local()?;
                if writes.contains(&id) || id == s.key {
                    return None;
                }
                writes.push(id);
            }
            _ => (),
        }
    }
    if s.left == s.right
        || writes
            .iter()
            .any(|&id| f.params.iter().any(|a| a.local == id))
    {
        return None;
    }
    writes.retain(|&id| id != s.left && id != s.right);
    // The only surviving values of the search are the two equal bounds.
    // Exclude aliases, hidden borrows, additional table writes, and any
    // use of an eliminated scratch slot, even as an array subscript.
    let mut stores = 0;
    let mut step_writes = 0;
    for (k, stmt) in f.statements.iter().enumerate() {
        if let Assign(dst, _) = stmt {
            stores += usize::from(dst.root == Root::Local(table.array));
            step_writes += usize::from(matches!(&table.step,Read(x) if x==dst));
        }
        if inside[k] {
            continue;
        }
        match stmt {
            Assign(dst, value) => {
                match value {
                    Use(_) | Prim(..) | Value::Convert(..) | Value::ArrayRepeat(U32(_)) => (),
                    Value::Call(_, args) if args.iter().all(|a| matches!(a, Arg::Value(_))) => (),
                    _ => return None,
                }
                if let Some(id) = dst.as_local() {
                    if writes.contains(&id) {
                        return None;
                    }
                } else if dst.root != Root::Local(table.array) {
                    return None;
                }
            }
            Stmt::Block(_)
            | Stmt::End(_)
            | Loop(..)
            | Stmt::If(..)
            | Break(_)
            | Stmt::Continue(_)
            | Stmt::Return(_) => (),
            _ => return None,
        }
        for x in stmt.operands() {
            if let Read(src) = x {
                let Root::Local(id) = src.root else {
                    return None;
                };
                if writes.contains(&id)
                    || src
                        .path
                        .iter()
                        .any(|p| matches!(p, Proj::Element(Index::Local(i)) if writes.contains(i)))
                {
                    return None;
                }
            }
        }
    }
    if stores != 2 || step_writes != usize::from(matches!(table.step, Read(_))) {
        return None;
    }
    Some((0..site.0).filter(|&i| inside[i]).map(StmtId).collect())
}

pub(super) fn rewrite(p: &Program, facts: &Facts<'_>) -> Option<Function> {
    let f = facts.f;
    if f.params.iter().any(|a| a.mode != Mode::Value) || facts.loops.len() != 2 {
        return None;
    }
    let top = facts.flat(f.body?)?;
    let [before @ .., consumer, Stmt::Return(_)] = top.as_slice() else {
        return None;
    };
    let end = before.iter().position(|s| matches!(s, Loop(..)))?;
    let table = progression(p, facts, &before[..=end])?;
    let c = facts.counted(consumer)?;
    let triple = c.ops.windows(3).find(|w| {
        matches!(w, [Assign(_,Use(start)), Assign(_,Use(n)), Loop(..)]
            if word(start) == Some(0) && word(n) == Some(table.len as u64))
    })?;
    let [Assign(left, Use(_)), Assign(right, Use(_)), stmt] = triple else {
        return None;
    };
    let s = search(p, facts, &table, stmt, left, right)?;
    let site = StmtId(f.statements.iter().position(|v| std::ptr::eq(v, *stmt))?);
    let arena = slots(f, site, &table, &s)?;
    let mut out = f.clone();
    for id in &arena {
        out.statements[id.0] = Stmt::Block(vec![])
    }
    let mut ids = arena.into_iter();
    let mut emit = |stmt| {
        let id = ids.next()?;
        out.statements[id.0] = stmt;
        Some(id)
    };
    let mut tmp = |like: LocalId| {
        let slot = Place::local(LocalId(out.locals.len()));
        out.locals.push(f.locals[like.0].clone());
        slot
    };
    let bias = tmp(s.key);
    let span = tmp(s.key);
    let cap = tmp(s.key);
    let key = tmp(s.key);
    let num = tmp(s.key);
    let rank = tmp(s.key);
    let flag = tmp(c.flag);
    let d = table.step;
    // min(n, floor((key + bias)/d)), clamping BEFORE addition.
    // The fill check established n*d <= u32::MAX and d > 0.
    let mut block = vec![
        emit(Assign(
            bias.clone(),
            Prim(
                Op::Sub,
                Overflow::Wrapping,
                d.clone(),
                U32(u32::from(!s.upper)),
            ),
        ))?,
        emit(Assign(
            span.clone(),
            Prim(Op::Mul, Overflow::Wrapping, d.clone(), U32(table.len)),
        ))?,
        emit(Assign(
            cap.clone(),
            Prim(Op::Sub, Overflow::Wrapping, Read(span), Read(bias.clone())),
        ))?,
        emit(Assign(
            flag.clone(),
            Prim(
                Op::Gt,
                Overflow::Checked,
                Read(Place::local(s.key)),
                Read(cap.clone()),
            ),
        ))?,
    ];
    let high = emit(Assign(key.clone(), Use(Read(cap))))?;
    let low = emit(Assign(key.clone(), Use(Read(Place::local(s.key)))))?;
    block.push(emit(Stmt::If(Read(flag), high, low))?);
    block.push(emit(Assign(
        num.clone(),
        Prim(Op::Add, Overflow::Wrapping, Read(key), Read(bias)),
    ))?);
    // For small spans multiply by ceil(2^k/d). The excess is < num/2^k
    // and hence < 1/d, too small to cross the next integer boundary.
    let max = table.len as u64 * table.max as u64;
    let bits = (max * table.max as u64).ilog2() + 1;
    if bits < 32 && max * (1u64 << bits).div_ceil(table.min as u64) <= u32::MAX as u64 {
        let q = tmp(s.key);
        let reciprocal = tmp(s.key);
        let scaled = tmp(s.key);
        for stmt in [
            Assign(
                q.clone(),
                Prim(Op::Div, Overflow::Checked, U32((1 << bits) - 1), d),
            ),
            Assign(
                reciprocal.clone(),
                Prim(Op::Add, Overflow::Wrapping, Read(q), U32(1)),
            ),
            Assign(
                scaled.clone(),
                Prim(Op::Mul, Overflow::Wrapping, Read(num), Read(reciprocal)),
            ),
            Assign(
                rank.clone(),
                Prim(Op::Shr, Overflow::Wrapping, Read(scaled), U32(bits)),
            ),
        ] {
            block.push(emit(stmt)?)
        }
    } else {
        block.push(emit(Assign(
            rank.clone(),
            Prim(Op::Div, Overflow::Checked, Read(num), d),
        ))?);
    }
    let ty = f.locals[s.left.0].ty;
    block.push(emit(Assign(
        left.clone(),
        Value::Convert(Overflow::Wrapping, Read(rank), ty),
    ))?);
    block.push(emit(Assign(right.clone(), Use(Read(left.clone()))))?);
    out.statements[site.0] = Stmt::Block(block);
    Some(out)
}
