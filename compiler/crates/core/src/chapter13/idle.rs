//! Parameters that an inductive type's declaration says nothing about.
//!
//! A type that proofs can't describe, such as a function's model type, may
//! stand only there: the inductive type is then the same whatever its
//! argument is. A trait's interface is one for a receiver that no law of the
//! trait speaks about (`Kernel.fillIdle`).

use super::lookup::declared;
use crate::layered::LayeredVec;
use crate::proof_kernel::{Inductive, Term};

/// The inductive type whose parameters are the first arguments of the
/// constant `n`: `n` is the type, one of its constructors or its recursor
/// (`TypeDecls.paramsOf`).
pub(super) fn params_of<'a>(all: &'a LayeredVec<Inductive>, n: &str) -> Option<&'a Inductive> {
    declared(all, n).or_else(|| {
        let (of, last) = n.rsplit_once('.')?;
        declared(all, of).filter(|d| last == "rec" || d.ctors.iter().any(|c| c.name == n))
    })
}

/// The declaration of `d` says nothing about its `i`-th parameter: it is
/// nowhere in the types of `d` and of its constructors, but as such a
/// parameter of an inductive type. `seen` holds the parameters met so far
/// (`Kernel.idleParam`): one that isn't idle ends the whole walk, so each is
/// judged once.
pub(super) fn idle_param<'a>(
    all: &'a LayeredVec<Inductive>,
    seen: &mut Vec<(&'a str, usize)>,
    d: &'a Inductive,
    i: usize,
) -> bool {
    if seen.contains(&(&d.name, i)) {
        return true;
    }
    if i >= d.params as usize {
        return false;
    }
    seen.push((&d.name, i));
    let mut types = std::iter::once(&*d.r#type).chain(d.ctors.iter().map(|c| &*c.r#type));
    types.all(|t| {
        let mut t = t;
        for _ in 0..i {
            let Term::Pi { body, .. } = t else {
                return false;
            };
            t = body;
        }
        matches!(t, Term::Pi { body, .. } if absent(all, seen, 0, body))
    })
}

/// The bound variable `k` is nowhere in `t`, but as an idle parameter of an
/// inductive type (`Kernel.absent`).
fn absent<'a>(
    all: &'a LayeredVec<Inductive>,
    seen: &mut Vec<(&'a str, usize)>,
    k: u32,
    t: &'a Term,
) -> bool {
    match t {
        Term::Bound { index } => *index != k,
        Term::App { .. } => {
            let (mut head, mut args) = (t, vec![]);
            while let Term::App { r#fn, arg } = head {
                args.push(&**arg);
                head = r#fn;
            }
            args.reverse();
            let of = match head {
                Term::Constant { name, .. } => declared(all, name),
                _ => None,
            };
            absent(all, seen, k, head)
                && args.into_iter().enumerate().all(|(j, a)| {
                    let here = matches!(a, Term::Bound { index } if *index == k);
                    here && of.is_some_and(|d| idle_param(all, seen, d, j))
                        || absent(all, seen, k, a)
                })
        }
        Term::Lam { domain, body } | Term::Pi { domain, body } => {
            absent(all, seen, k, domain) && absent(all, seen, k + 1, body)
        }
        Term::LetE {
            r#type,
            value,
            body,
        } => {
            absent(all, seen, k, r#type)
                && absent(all, seen, k, value)
                && absent(all, seen, k + 1, body)
        }
        Term::Sort { .. } | Term::Constant { .. } | Term::Nat { .. } => true,
    }
}
