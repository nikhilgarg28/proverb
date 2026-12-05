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
