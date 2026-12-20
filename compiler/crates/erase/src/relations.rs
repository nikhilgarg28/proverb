//! Bounded consequences of checked unsigned comparisons. Used by the
//! Core planner and by the fallback for already erased runtime programs.
use crate::{Bound, Op};
use Bound::Literal;
#[derive(Clone, Copy)]
pub struct Order(pub Bound, pub bool, pub Bound);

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

pub fn add(facts: &mut Vec<Order>, fact: Order) {
    if facts.len() < 24 {
        facts.push(fact);
    }
}
pub fn decide(facts: &[Order], op: Op, x: Bound, y: Bound) -> Option<bool> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bound::Local, LocalId};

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
