//! Local consequences of checked evidence. Never search for a proof or
//! propagate a fact across a write, call, backedge or join.
use proverb_erase::*;

pub(super) fn candidate(f: &Function) -> bool {
    f.statements.len() <= 512
        && f.statements.iter().any(|s| matches!(s, Stmt::If(..)))
        && f.statements.iter().any(|s| {
            matches!(
                s,
                Stmt::Unreachable
                    | Stmt::Order { .. }
                    | Stmt::Assign(
                        _,
                        Value::Prim(Op::Add | Op::Sub, Overflow::Proved, ..) | Value::Call(..)
                    )
            )
        })
}

fn local(o: &Operand) -> Option<LocalId> {
    match o {
        Operand::Read(p) => p.as_local(),
        _ => None,
    }
}

// Reverse operand order while keeping the predicate equivalent.
fn swap(op: Op) -> Option<Op> {
    Some(match op {
        Op::Gt => Op::Lt,
        Op::Ge => Op::Le,
        Op::Lt => Op::Gt,
        Op::Le => Op::Ge,
        Op::Eq | Op::Ne => op,
        _ => return None,
    })
}

fn interval(lo: u32, hi: u32, op: Op, n: u32) -> Option<bool> {
    match op {
        Op::Lt if hi < n || lo >= n => Some(hi < n),
        Op::Le if hi <= n || lo > n => Some(hi <= n),
        Op::Gt if lo > n || hi <= n => Some(lo > n),
        Op::Ge if lo >= n || hi < n => Some(lo >= n),
        Op::Eq | Op::Ne if n < lo || n > hi => Some(op == Op::Ne),
        Op::Eq | Op::Ne if lo == hi => Some(op == Op::Eq),
        _ => None,
    }
}

fn known(
    p: &Program,
    f: &Function,
    prior: &Stmt,
    op: Op,
    a: &Operand,
    b: &Operand,
) -> Option<bool> {
    let Stmt::Assign(dst, value) = prior else {
        return None;
    };
    let d = dst.as_local()?;
    // A borrowed destination might also update another name for an operand.
    if f.params
        .iter()
        .any(|arg| arg.local == d && arg.mode != Mode::Value)
    {
        return None;
    }
    let ty = &p.types[f.locals[d.0].ty.0];
    if !matches!(ty, Type::U32 | Type::Integer { signed: false, .. }) {
        return None;
    }
    if let Value::Prim(kind @ (Op::Sub | Op::Add), Overflow::Proved, x, y) = value {
        // Non-wrapping unsigned subtraction implies x >= y. Both operands
        // must still denote the same values. A sum is >= either summand.
        let ge = |lhs: &Operand, rhs: &Operand| {
            if *kind == Op::Sub {
                local(lhs).is_some_and(|l| l != d)
                    && local(rhs).is_some_and(|l| l != d)
                    && lhs == x
                    && rhs == y
            } else {
                local(lhs) == Some(d)
                    && local(rhs).is_some_and(|l| l != d)
                    && (rhs == x || rhs == y)
            }
        };
        if ge(a, b) || ge(b, a) {
            return match if ge(a, b) { op } else { swap(op)? } {
                Op::Ge => Some(true),
                Op::Lt => Some(false),
                _ => None,
            };
        }
    }
    if *ty != Type::U32 {
        return None;
    }
    let (op, n) = match (a, b) {
        (o, Operand::U32(n)) if local(o) == Some(d) => (op, *n),
        (Operand::U32(n), o) if local(o) == Some(d) => (swap(op)?, *n),
        _ => return None,
    };
    let (lo, hi) = match value {
        Value::Call(id, _) => {
            let callee = &p.functions[*id];
            if callee.body.is_none() || callee.statements.len() > 512 {
                return None;
            }
            (0, callee.result_limit()? - 1)
        }
        Value::Prim(Op::Add, Overflow::Proved, Operand::U32(k), _)
        | Value::Prim(Op::Add, Overflow::Proved, _, Operand::U32(k)) => (*k, u32::MAX),
        Value::Prim(Op::Sub, Overflow::Proved, _, Operand::U32(k)) => (0, u32::MAX - k),
        _ => return None,
    };
    interval(lo, hi, op, n)
}

// Falling off the end of a loop body is an implicit backedge too.
fn exits(f: &Function, id: StmtId, fuel: u8) -> bool {
    if fuel == 0 {
        return false;
    }
    match &f.statements[id.0] {
        Stmt::Break(_)
        | Stmt::Return(_)
        | Stmt::ReturnBelow(..)
        | Stmt::Abort
        | Stmt::Unreachable => true,
        Stmt::Block(items) => items.last().is_some_and(|last| exits(f, *last, fuel - 1)),
        Stmt::If(_, a, b) => exits(f, *a, fuel - 1) && exits(f, *b, fuel - 1),
        _ => false,
    }
}

// Core's short-circuit lowering can wrap the test in a single-trip loop.
// Reject any backedge and require the test to be the entire loop body.
pub(super) fn branch(f: &Function, id: StmtId) -> Option<StmtId> {
    let Stmt::Loop(label, body) = &f.statements[id.0] else {
        return Some(id);
    };
    let Stmt::Block(children) = &f.statements[body.0] else {
        return None;
    };
    let [test] = children.as_slice() else {
        return None;
    };
    // An earlier statement might continue even if the last one exits.
    (exits(f, *test, 8)
        && !f
            .statements
            .iter()
            .any(|s| matches!(s, Stmt::Continue(l) if l == label)))
    .then_some(*test)
}

fn impossible(f: &Function, id: StmtId) -> bool {
    match &f.statements[id.0] {
        Stmt::Unreachable => true,
        Stmt::Block(items) => {
            matches!(items.as_slice(),[only] if matches!(f.statements[only.0],Stmt::Unreachable))
        }
        _ => false,
    }
}

// The verifier guarantees single-parent nonempty instructions. Empty the
// discarded subtree so summaries and verification see precisely the live IR.
pub(super) fn select(f: &mut Function, id: StmtId, take: bool) {
    let Stmt::If(_, yes, no) = f.statements[id.0] else {
        return;
    };
    let (keep, drop) = if take { (yes, no) } else { (no, yes) };
    f.statements[id.0] = Stmt::Block(vec![keep]);
    let mut work = vec![drop];
    while let Some(i) = work.pop() {
        match std::mem::replace(&mut f.statements[i.0], Stmt::Block(vec![])) {
            Stmt::Block(items) => work.extend(items),
            Stmt::Loop(_, child) => work.push(child),
            Stmt::If(_, a, b) => work.extend([a, b]),
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseMove(_, arms)
            | Stmt::CaseShared(_, arms) => work.extend(arms.into_iter().map(|a| a.body)),
            _ => (),
        }
    }
}

pub(super) fn rewrite(p: &Program, f: &Function) -> Option<Function> {
    let mut out = None;
    // Children precede parents. Process inner guards before deleting arms.
    for (index, s) in f.statements.iter().enumerate() {
        if let Stmt::If(test, a, b) = s
            && local(test).is_some()
            && (impossible(f, *a) || impossible(f, *b))
        {
            select(
                out.get_or_insert_with(|| f.clone()),
                StmtId(index),
                impossible(f, *b),
            );
        }
        let Stmt::Block(items) = s else { continue };
        for w in items.windows(3) {
            let Stmt::Assign(dst, Value::Prim(op, Overflow::Checked, a, b)) = &f.statements[w[1].0]
            else {
                continue;
            };
            if !op.is_comparison() {
                continue;
            }
            let Some(id) = branch(f, w[2]) else { continue };
            let Stmt::If(test, ..) = &f.statements[id.0] else {
                continue;
            };
            if local(test).is_none() || dst.as_local() != local(test) {
                continue;
            }
            if let Some(take) = known(p, f, &f.statements[w[0].0], *op, a, b) {
                let body = out.get_or_insert_with(|| f.clone());
                body.statements[w[1].0] =
                    Stmt::Assign(dst.clone(), Value::Use(Operand::Bool(take)));
                select(body, id, take);
            }
        }
    }
    super::orders::rewrite(p, f, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn read(i: usize) -> Operand {
        Operand::Read(Place::local(LocalId(i)))
    }
    fn function(statements: Vec<Stmt>) -> Function {
        Function {
            name: String::new(),
            linkage: Linkage::Internal,
            result: TypeId(0),
            locals: vec![
                Local {
                    name: String::new(),
                    ty: TypeId(0)
                };
                3
            ],
            params: vec![],
            body: Some(StmtId(statements.len() - 1)),
            statements,
        }
    }
    #[test]
    fn only_exact_impossibility_eliminates_a_branch() {
        let mut f = function(vec![
            Stmt::Unreachable,
            Stmt::Block(vec![StmtId(0)]),
            Stmt::Return(Operand::U32(7)),
            Stmt::If(read(0), StmtId(1), StmtId(2)),
        ]);
        let p = Program::default();
        let out = rewrite(&p, &f).unwrap();
        assert_eq!(out.statements[3], Stmt::Block(vec![StmtId(2)]));
        f.statements[0] = Stmt::Abort;
        assert!(rewrite(&p, &f).is_none());
        let with_effect = function(vec![
            Stmt::Assert(read(1)),
            Stmt::Unreachable,
            Stmt::Block(vec![StmtId(0), StmtId(1)]),
            Stmt::Return(Operand::U32(7)),
            Stmt::If(read(0), StmtId(2), StmtId(3)),
        ]);
        assert!(rewrite(&p, &with_effect).is_none());
    }
    #[test]
    fn loop_wrappers_must_exclude_early_and_implicit_backedges() {
        let mut f = function(vec![
            Stmt::Continue(0),
            Stmt::Break(0),
            Stmt::Block(vec![StmtId(0), StmtId(1)]),
            Stmt::Return(Operand::U32(7)),
            Stmt::If(read(0), StmtId(2), StmtId(3)),
            Stmt::Block(vec![StmtId(4)]),
            Stmt::Loop(0, StmtId(5)),
        ]);
        assert_eq!(branch(&f, StmtId(6)), None);
        f.statements[0] = Stmt::End(LocalId(2));
        assert_eq!(branch(&f, StmtId(6)), Some(StmtId(4)));
        f.statements[1] = Stmt::End(LocalId(1));
        assert_eq!(branch(&f, StmtId(6)), None);
    }
    #[test]
    fn ordered_math_requires_unsigned_proved_and_unchanged_values() {
        let mut p = Program {
            types: vec![Type::U32],
            ..Default::default()
        };
        let f = function(vec![Stmt::Abort]);
        let math = |dst, op, mode| {
            Stmt::Assign(
                Place::local(LocalId(dst)),
                Value::Prim(op, mode, read(0), read(1)),
            )
        };
        let sub = math(2, Op::Sub, Overflow::Proved);
        assert_eq!(known(&p, &f, &sub, Op::Lt, &read(0), &read(1)), Some(false));
        assert_eq!(known(&p, &f, &sub, Op::Le, &read(1), &read(0)), Some(true));
        assert_eq!(known(&p, &f, &sub, Op::Eq, &read(0), &read(1)), None);
        assert_eq!(
            known(
                &p,
                &f,
                &math(2, Op::Add, Overflow::Proved),
                Op::Ge,
                &read(2),
                &read(0)
            ),
            Some(true)
        );
        for bad in [
            math(0, Op::Sub, Overflow::Proved),
            math(2, Op::Sub, Overflow::Wrapping),
        ] {
            assert_eq!(known(&p, &f, &bad, Op::Lt, &read(0), &read(1)), None);
        }
        p.types[0] = Type::Integer {
            bits: 32,
            signed: true,
        };
        assert_eq!(known(&p, &f, &sub, Op::Lt, &read(0), &read(1)), None);
    }
}
