//! Bounded propagation of the unsigned relations preserved by erasure.
//! Facts belong to a path. Never merge environments or iterate to a fixpoint.
use super::guards::{branch, select};
use Bound::{Literal, Local};
use proverb_erase::*;

#[derive(Clone, Copy)]
struct Order(Bound, bool, Bound);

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

impl Order {
    fn weaker(self, a: Bound, b: Bound) -> Option<bool> {
        let Self(l, strict, r) = self;
        // x < 128 implies x <= 127. Widen before adding the strict step.
        let diff = |x, y| match (x, y) {
            (Literal(x), Literal(y)) => Some(i128::from(y) - i128::from(x)),
            _ if x == y => Some(0),
            _ => None,
        };
        let slack = diff(a, l)? + diff(r, b)? + i128::from(strict);
        (slack >= 0).then_some(slack > 0)
    }

    fn decide(self, op: Op, x: Bound, y: Bound) -> Option<bool> {
        if let Some(strict) = self.weaker(x, y) {
            match op {
                Op::Le => return Some(true),
                Op::Gt => return Some(false),
                Op::Lt | Op::Ne if strict => return Some(true),
                Op::Ge | Op::Eq if strict => return Some(false),
                _ => (),
            }
        }
        let strict = self.weaker(y, x)?;
        match op {
            Op::Ge => Some(true),
            Op::Lt => Some(false),
            Op::Gt | Op::Ne if strict => Some(true),
            Op::Le | Op::Eq if strict => Some(false),
            _ => None,
        }
    }
}

fn add(facts: &mut Vec<Order>, fact: Order) {
    if facts.len() < 24 {
        facts.push(fact);
    }
}
fn decide(facts: &[Order], op: Op, x: Bound, y: Bound) -> Option<bool> {
    if matches!(op, Op::Eq | Op::Ne)
        && facts.iter().any(|fact| fact.weaker(x, y).is_some())
        && facts.iter().any(|fact| fact.weaker(y, x).is_some())
    {
        return Some(op == Op::Eq);
    }
    for &fact in facts {
        if let Some(answer) = fact.decide(op, x, y) {
            return Some(answer);
        }
    }
    // One bounded transitivity rule. No recursive search.
    for &Order(a, s, b) in facts {
        if a != x && a != y {
            continue;
        }
        for &Order(c, t, d) in facts {
            if b == c
                && let Some(answer) = Order(a, s || t, d).decide(op, x, y)
            {
                return Some(answer);
            }
        }
    }
    None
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weakening_preserves_every_decided_comparison() {
        let x = Local(LocalId(0));
        let y = Local(LocalId(1));
        let terms = [x, y, Literal(0), Literal(1), Literal(2), Literal(u64::MAX)];
        for i in [0, 1, 2, 3, u64::MAX - 1, u64::MAX] {
            for j in [0, 1, 2, 3, u64::MAX - 1, u64::MAX] {
                let value = |v| match v {
                    Literal(n) => n,
                    v if v == x => i,
                    _ => j,
                };
                for a in terms {
                    for b in terms {
                        if value(a) > value(b) {
                            continue;
                        }
                        let fact = Order(a, value(a) < value(b), b);
                        for l in terms {
                            for r in terms {
                                let (u, v) = (value(l), value(r));
                                for (op, expected) in [
                                    (Op::Lt, u < v),
                                    (Op::Le, u <= v),
                                    (Op::Gt, u > v),
                                    (Op::Ge, u >= v),
                                    (Op::Eq, u == v),
                                    (Op::Ne, u != v),
                                ] {
                                    if let Some(ans) = fact.decide(op, l, r) {
                                        assert_eq!(ans, expected);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
