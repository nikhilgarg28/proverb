//! Bounded propagation of the unsigned relations preserved by erasure.
//! Facts belong to a path. Never merge environments or iterate to a fixpoint.
use super::guards::{branch, select};
use Bound::{Literal, Local};
use proverb_erase::*;

use proverb_erase::relations::{Order, add, decide};
fn term(x: &Operand) -> Option<Bound> {
    match x {
        Operand::Read(p) => Some(Local(p.as_local()?)),
        Operand::U32(n) => Some(Literal(*n as u64)),
        Operand::Integer {
            signed: false,
            value: IntegerValue::Unsigned(n),
            ..
        } => Some(Literal((*n).try_into().ok()?)),
        _ => None,
    }
}

// Only unsigned comparisons have the ordering used by Core's Nat.le.
// Capture the test before visiting either arm. No fact crosses the join.
fn arms(p: &Program, f: &Function, s: &Stmt, test: &Operand) -> Option<(Order, Order)> {
    let Stmt::Assign(dst, Value::Prim(op, Overflow::Checked, a, b)) = s else {
        return None;
    };
    let d = dst.as_local()?;
    if term(test) != Some(Local(d))
        || f.params
            .iter()
            .any(|a| a.local == d && a.mode != Mode::Value)
    {
        return None;
    }
    let x = term(a)?;
    let y = term(b)?;
    for v in [x, y] {
        if let Local(l) = v
            && !matches!(
                p.types[f.locals[l.0].ty.0],
                Type::U32 | Type::Integer { signed: false, .. }
            )
        {
            return None;
        }
    }
    let (x, y, strict) = match op {
        Op::Lt => (x, y, true),
        Op::Le => (x, y, false),
        Op::Gt => (y, x, true),
        Op::Ge => (y, x, false),
        _ => return None,
    };
    Some((Order(x, strict, y), Order(y, !strict, x)))
}

fn walk(
    p: &Program,
    f: &Function,
    id: StmtId,
    mut facts: Vec<Order>,
    depth: u8,
    out: &mut Option<Function>,
) {
    if depth == 0 {
        return;
    }
    let Stmt::Block(items) = &f.statements[id.0] else {
        return;
    };
    for (i, &site) in items.iter().enumerate() {
        // A previous decision may have discarded this entire subtree.
        if out.as_ref().is_some_and(
            |body| matches!(&body.statements[site.0],Stmt::Block(empty) if empty.is_empty()),
        ) {
            continue;
        }
        match &f.statements[site.0] {
            Stmt::Order {
                left,
                strict,
                right,
                ..
            } => add(&mut facts, Order(*left, *strict, *right)),
            Stmt::Assign(dst, v) => {
                let Some(d) = dst.as_local() else {
                    facts.clear();
                    continue;
                };
                if let Value::Prim(op, Overflow::Checked, a, b) = v
                    && op.is_comparison()
                    && let (Some(x), Some(y)) = (term(a), term(b))
                    && let Some(take) = decide(&facts, *op, x, y)
                {
                    let body = out.get_or_insert_with(|| f.clone());
                    body.statements[site.0] =
                        Stmt::Assign(dst.clone(), Value::Use(Operand::Bool(take)));
                    if let Some(&next) = items.get(i + 1)
                        && let Some(test) = branch(f, next)
                        && let Stmt::If(o, ..) = &f.statements[test.0]
                        && term(o) == Some(Local(d))
                    {
                        select(body, test, take);
                    }
                }
                if matches!(v, Value::Call(..) | Value::CallPtr(..))
                    || f.params
                        .iter()
                        .any(|a| a.local == d && a.mode != Mode::Value)
                {
                    facts.clear();
                    continue;
                }
                facts.retain(|Order(a, _, b)| *a != Local(d) && *b != Local(d));
                if let Value::Use(o) = v
                    && let Some(Local(src)) = term(o)
                    && !f
                        .params
                        .iter()
                        .any(|a| a.local == src && a.mode != Mode::Value)
                {
                    let copy = |x| if x == Local(src) { Local(d) } else { x };
                    for j in 0..facts.len() {
                        let Order(a, s, b) = facts[j];
                        if a == Local(src) || b == Local(src) {
                            add(&mut facts, Order(copy(a), s, copy(b)));
                        }
                    }
                }
            }
            Stmt::If(test, a, b) => {
                let mut no = std::mem::take(&mut facts);
                let mut yes = no.clone();
                if i > 0
                    && let Some((pos, neg)) = arms(p, f, &f.statements[items[i - 1].0], test)
                {
                    add(&mut yes, pos);
                    add(&mut no, neg);
                }
                walk(p, f, *a, yes, depth - 1, out);
                walk(p, f, *b, no, depth - 1, out);
            }
            Stmt::Block(_) => walk(p, f, site, std::mem::take(&mut facts), depth - 1, out),
            Stmt::Loop(_, body) => {
                let initial = if branch(f, site).is_some() {
                    std::mem::take(&mut facts)
                } else {
                    facts.clear();
                    vec![]
                };
                walk(p, f, *body, initial, depth - 1, out);
            }
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseShared(_, arms)
            | Stmt::CaseMove(_, arms) => {
                facts.clear();
                for a in arms {
                    walk(p, f, a.body, vec![], depth - 1, out);
                }
            }
            Stmt::End(l) => facts.retain(|Order(a, _, b)| *a != Local(*l) && *b != Local(*l)),
            _ => facts.clear(),
        }
    }
}

pub(super) fn rewrite(p: &Program, f: &Function, out: &mut Option<Function>) {
    if let Some(root) = f.body
        && f.statements.iter().any(|s| matches!(s, Stmt::Order { .. }))
    {
        walk(p, f, root, vec![], 32, out);
    }
}
