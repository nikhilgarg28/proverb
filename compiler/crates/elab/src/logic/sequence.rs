//! Shared runtime capture and erased proof-term representation.
//! Runtime captures are current reads; logical proof values/rewrite equations
//! keep the immutable terms captured when their statements were checked.
use super::*;
use proverb_syntax::Span;

#[derive(Clone)]
pub(super) enum RuntimeValue {
    Available(Term, usize),
    Moved(Span),
    HeldBy(Span),
    Uninitialized,
}

pub(super) fn checked_let(ty: Term, value: Term, body: Term) -> Term {
    // No reference to the fresh binder is needed: source logical bindings are
    // substituted hygienically. Retain the checked value even when unused so
    // ordinary core admission rechecks every erased source proof expression.
    Term::LetE {
        r#type: Box::new(ty),
        value: Box::new(value),
        body: Box::new(traits::shifted(&body, 1, 0)),
    }
}

pub(super) fn checked_lets(checks: Vec<(Term, Term)>, body: Term) -> Term {
    if checks.is_empty() {
        return body;
    }
    // Every check was captured in the original scope. Lift each term
    // directly to its final depth instead of repeatedly lifting the tail.
    let body = traits::shifted(&body, checks.len() as u32, 0);
    checks
        .into_iter()
        .enumerate()
        .rev()
        .fold(body, |body, (depth, (ty, value))| {
            let lift = |term| {
                if depth == 0 {
                    term
                } else {
                    traits::shifted(&term, depth as u32, 0)
                }
            };
            Term::LetE {
                r#type: Box::new(lift(ty)),
                value: Box::new(lift(value)),
                body: Box::new(body),
            }
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_batch_preserves_the_binders_in_ordered_checks_and_the_tail() {
        let first = (c("Nat"), Term::Bound { index: 0 });
        let second = (c("Bool"), Term::Bound { index: 1 });
        let tail = lam(c("Nat"), Term::Bound { index: 1 });
        assert_eq!(
            checked_lets(vec![first.clone(), second.clone()], tail.clone()),
            checked_let(first.0, first.1, checked_let(second.0, second.1, tail))
        );
    }
}
