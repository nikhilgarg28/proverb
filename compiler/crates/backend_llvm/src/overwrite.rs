//! A complete first write to a local integer array (RFC 0075).
//!
//! Recognize a zero-based, unit-stride filling loop with one exit at the
//! exact array length. The replacement operation emitted by erasure reads
//! the old element before storing its successor. Before the first write at
//! i the old value is the repeat literal, so substitute that literal too.
//! Decline on aliases, early exits, other reads, or an unknown recurrence.
//! The source program and its checked initialization obligations are intact.
use proverb_erase::*;
use std::collections::HashMap;

#[derive(Default)]
pub(crate) struct Plan {
    // None skips a repeat. Some(v) replaces the old element read with v.
    pub edits: HashMap<usize, Option<Operand>>,
}

fn literal(o: &Operand) -> Option<u64> {
    match o {
        Operand::U32(n) => Some(u64::from(*n)),
        Operand::Integer {
            value: IntegerValue::Unsigned(n),
            ..
        } => (*n).try_into().ok(),
        _ => None,
    }
}

// Edits are keyed by statement identity. Shared subtrees could execute
// outside the loop as well, so require a tree.
fn tree(f: &Function) -> bool {
    let mut seen = vec![false; f.statements.len()];
    let mut visit = |i: StmtId| !std::mem::replace(&mut seen[i.0], true);
    f.statements.iter().all(|s| match s {
        Stmt::Block(ss) => ss.iter().copied().all(&mut visit),
        Stmt::Loop(_, b) => visit(*b),
        Stmt::If(_, t, e) => visit(*t) && visit(*e),
        Stmt::Case(_, arms)
        | Stmt::CaseMove(_, arms)
        | Stmt::CasePlace(_, arms)
        | Stmt::CaseShared(_, arms) => arms.iter().all(|a| visit(a.body)),
        _ => true,
    })
}

fn flat(f: &Function, root: StmtId) -> Vec<StmtId> {
    let mut stack = vec![root];
    let mut out = Vec::new();
    while let Some(i) = stack.pop() {
        match &f.statements[i.0] {
            Stmt::Block(ss) => stack.extend(ss.iter().rev().copied()),
            Stmt::End(_) => {}
            _ => out.push(i),
        }
    }
    out
}

// Only assignments that cannot create or pass a reference to the array
// or the induction variable. Effects of calls by value remain in order.
fn direct(s: &Stmt) -> bool {
    match s {
        Stmt::Assign(
            _,
            Value::StorageSlot(_)
            | Value::SlotArray(_)
            | Value::Use(_)
            | Value::ArrayRepeat(_)
            | Value::Prim(..)
            | Value::Convert(..)
            | Value::Count(..)
            | Value::Not(_)
            | Value::Neg(..),
        ) => true,
        Stmt::Assign(_, Value::Call(_, args)) => args.iter().all(|a| matches!(a, Arg::Value(_))),
        _ => false,
    }
}

struct Candidate {
    init: usize,
    value: Operand,
    old: Vec<usize>,
    written: bool,
}

fn analyze(p: &Program, f: &Function) -> Option<Plan> {
    if !f
        .statements
        .iter()
        .any(|s| matches!(s, Stmt::Assign(_, Value::ArrayRepeat(_))))
        || !tree(f)
    {
        return None;
    }
    let at = |i: &StmtId| &f.statements[i.0];
    let top = flat(f, f.body?);
    let pos = top.iter().position(|i| matches!(at(i), Stmt::Loop(..)))?;
    let Stmt::Loop(label, test) = at(&top[pos]) else {
        return None;
    };
    let header = flat(f, *test);
    let [cmp, branch] = header.as_slice() else {
        return None;
    };
    let Stmt::Assign(cond, Value::Prim(Op::Lt, _, Operand::Read(counter), limit)) = at(cmp) else {
        return None;
    };
    let i = counter.as_local()?;
    let bound = literal(limit)?;
    let Stmt::If(Operand::Read(flag), yes, no) = at(branch) else {
        return None;
    };
    if cond != flag
        || cond.as_local()? == i
        || f.params
            .iter()
            .any(|a| a.local == i || Some(a.local) == cond.as_local())
    {
        return None;
    }
    let exit = flat(f, *no);
    if !matches!(exit.as_slice(), [s] if matches!(at(s), Stmt::Break(n) if n == label)) {
        return None;
    }
    let body = flat(f, *yes);
    let [writes @ .., add, step, back] = body.as_slice() else {
        return None;
    };
    let Stmt::Assign(tmp, Value::Prim(Op::Add, _, Operand::Read(prev), one)) = at(add) else {
        return None;
    };
    let Stmt::Assign(next, Value::Use(Operand::Read(sum))) = at(step) else {
        return None;
    };
    if !matches!(at(back), Stmt::Continue(n) if n == label)
        || tmp.as_local()? == i
        || f.params.iter().any(|a| Some(a.local) == tmp.as_local())
        || prev != counter
        || next != counter
        || sum != tmp
        || literal(one)? != 1
    {
        return None;
    }

    let mut zero = false;
    let mut arrays = HashMap::<LocalId, Candidate>::new();
    for id in &top[..pos] {
        let s = at(id);
        if !direct(s) {
            return None;
        }
        let Stmt::Assign(dst, val) = s else {
            return None;
        };
        let local = dst.as_local()?;
        if local == i {
            zero = matches!(val, Value::Use(n) if literal(n) == Some(0));
        }
        for o in s.operands() {
            if let Operand::Read(Place {
                root: Root::Local(x),
                ..
            }) = o
            {
                arrays.remove(x);
            }
        }
        arrays.remove(&local);
        if let Value::ArrayRepeat(o) = val
            && literal(o).is_some()
            && let Type::Array(_, n) = p.types[f.locals[local.0].ty.0]
            && n == bound
            && !f.params.iter().any(|a| a.local == local)
        {
            arrays.insert(
                local,
                Candidate {
                    init: id.0,
                    value: o.clone(),
                    old: vec![],
                    written: false,
                },
            );
        }
    }
    if !zero || arrays.is_empty() {
        return None;
    }
    let current = [Proj::Element(Index::Local(i))];
    for id in writes {
        let s = at(id);
        if !direct(s) {
            return None;
        }
        let Stmt::Assign(dst, val) = s else {
            return None;
        };
        let Root::Local(d) = dst.root else {
            return None;
        };
        if d == i {
            return None;
        }
        for o in s.operands() {
            if let Operand::Read(Place {
                root: Root::Local(x),
                path,
            }) = o
                && let Some(a) = arrays.get_mut(x)
            {
                if path != &current || !matches!(val, Value::Use(_)) {
                    arrays.remove(x);
                } else if !a.written {
                    a.old.push(id.0);
                }
            }
        }
        if let Some(a) = arrays.get_mut(&d) {
            if dst.path != current {
                arrays.remove(&d);
            } else {
                a.written = true;
            }
        }
    }
    let mut plan = Plan::default();
    for a in arrays.into_values().filter(|a| a.written) {
        plan.edits.insert(a.init, None);
        for old in a.old {
            plan.edits.insert(old, Some(a.value.clone()));
        }
    }
    Some(plan)
}

pub(crate) fn plan(p: &Program, f: &Function) -> Plan {
    analyze(p, f).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn local(i: usize) -> Place {
        Place::local(LocalId(i))
    }
    fn read(i: usize) -> Operand {
        Operand::Read(local(i))
    }
    fn assign(i: usize, v: Value) -> Stmt {
        Stmt::Assign(local(i), v)
    }
    fn block(indices: &[usize]) -> Stmt {
        Stmt::Block(indices.iter().copied().map(StmtId).collect())
    }
    fn element() -> Place {
        local(0).element(Index::Local(LocalId(1)))
    }
    fn sample() -> (Program, Function) {
        let p = Program {
            types: vec![Type::Array(TypeId(1), 16), Type::U32, Type::Bool],
            ..Program::default()
        };
        let f = Function {
            name: "fill".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(1),
            locals: [0, 1, 2, 1, 1]
                .into_iter()
                .enumerate()
                .map(|(i, t)| Local {
                    name: format!("l{i}"),
                    ty: TypeId(t),
                })
                .collect(),
            body: Some(StmtId(13)),
            statements: vec![
                assign(0, Value::ArrayRepeat(Operand::U32(37))),
                assign(1, Value::Use(Operand::U32(0))),
                assign(
                    2,
                    Value::Prim(Op::Lt, Overflow::Checked, read(1), Operand::U32(16)),
                ),
                assign(3, Value::Use(Operand::Read(element()))),
                Stmt::Assign(element(), Value::Use(read(1))),
                assign(
                    4,
                    Value::Prim(Op::Add, Overflow::Proved, read(1), Operand::U32(1)),
                ),
                assign(1, Value::Use(read(4))),
                Stmt::Continue(0),
                block(&[3, 4, 5, 6, 7]),
                Stmt::Break(0),
                Stmt::If(read(2), StmtId(8), StmtId(9)),
                block(&[2, 10]),
                Stmt::Loop(0, StmtId(11)),
                block(&[0, 1, 12, 14]),
                Stmt::Return(read(3)),
            ],
        };
        (p, f)
    }

    #[test]
    fn forwards_the_initial_literal_to_the_replaced_value() {
        let (p, f) = sample();
        assert_eq!(
            plan(&p, &f).edits,
            HashMap::from([(0, None), (3, Some(Operand::U32(37)))])
        );
    }

    #[test]
    fn incomplete_or_aliased_writes_retain_the_repeat() {
        for (id, s) in [
            (1, assign(1, Value::Use(Operand::U32(1)))),
            (
                2,
                assign(
                    2,
                    Value::Prim(Op::Lt, Overflow::Checked, read(1), Operand::U32(15)),
                ),
            ),
            (
                3,
                assign(
                    3,
                    Value::Use(Operand::Read(local(0).element(Index::Literal(1)))),
                ),
            ),
            (3, assign(3, Value::Call(0, vec![Arg::Shared(local(0))]))),
            (3, assign(3, Value::Address(local(1)))),
            (3, Stmt::Break(0)),
            (3, assign(1, Value::Use(Operand::U32(3)))),
            (
                4,
                Stmt::Assign(local(0).element(Index::Literal(1)), Value::Use(read(1))),
            ),
            (
                5,
                assign(
                    4,
                    Value::Prim(Op::Add, Overflow::Proved, read(1), Operand::U32(2)),
                ),
            ),
            (13, block(&[0, 1, 12, 3, 14])),
        ] {
            let (p, mut f) = sample();
            f.statements[id] = s;
            assert!(plan(&p, &f).edits.is_empty(), "{:?}", f.statements[id]);
        }
    }
}
