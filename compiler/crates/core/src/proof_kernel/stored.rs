//! Kernel terms in a shared store (`Proverb.ProofKernel.Store` in the Lean
//! model).
//!
//! [`intern`] puts a term in a [`Store`] and [`unfold`] gives it back. What
//! a store holds depends on the order terms are put in, so the order is
//! fixed, here and in the model: a term's parts before the term, left to
//! right as the fields of [`Term`] are written, and a constant's name
//! before its levels.

use super::Term;
use proverb_store::terms::{Id, Store, View, numeral};

/// The id of `t` in `s`, putting in what `s` lacks. A numeral that is not
/// decimal digits is refused, as the kernel refuses it.
pub fn intern(s: &mut Store, t: &Term) -> Result<Id, String> {
    Ok(match t {
        Term::Sort { level } => s.sort(*level),
        Term::Bound { index } => s.bound(*index),
        Term::Constant { name, levels } => s.constant(name, levels),
        Term::App { r#fn, arg } => {
            let (f, a) = (intern(s, r#fn)?, intern(s, arg)?);
            s.app(f, a)
        }
        Term::Lam { domain, body } => {
            let (d, b) = (intern(s, domain)?, intern(s, body)?);
            s.lam(d, b)
        }
        Term::Pi { domain, body } => {
            let (d, b) = (intern(s, domain)?, intern(s, body)?);
            s.pi(d, b)
        }
        Term::LetE {
            r#type,
            value,
            body,
        } => {
            let (t, v, b) = (intern(s, r#type)?, intern(s, value)?, intern(s, body)?);
            s.let_e(t, v, b)
        }
        Term::Nat { value } if numeral(value) => s.nat(value),
        Term::Nat { .. } => return Err("invalid natural literal".into()),
    })
}

/// The kernel term `id` names in `s`, as a tree, or `None` if it has a
/// node of a Core term's own or a variable in scope.
pub fn unfold(s: &Store, id: Id) -> Option<Term> {
    let bx = |i| unfold(s, i).map(Box::new);
    Some(match s.kernel_view(id)? {
        View::Sort { level } => Term::Sort { level },
        View::Bound { index } => Term::Bound { index },
        View::Constant { name, levels } => Term::Constant {
            name: s.name(name).to_owned(),
            levels: s.items(levels),
        },
        View::App { r#fn, args } => {
            (s.args(args).into_iter()).try_fold(unfold(s, r#fn)?, |f, a| {
                Some(Term::App {
                    r#fn: Box::new(f),
                    arg: bx(a)?,
                })
            })?
        }
        View::Lam { domain, body } => Term::Lam {
            domain: bx(domain)?,
            body: bx(body)?,
        },
        View::Pi { domain, body } => Term::Pi {
            domain: bx(domain)?,
            body: bx(body)?,
        },
        View::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: bx(r#type)?,
            value: bx(value)?,
            body: bx(body)?,
        },
        View::Nat { value } => Term::Nat {
            value: s.name(value).to_owned(),
        },
        View::Local { .. } => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::corpus;
    use proverb_store::Bytes;
    use proverb_store::terms::Frozen;
    use std::sync::Arc;

    #[test]
    fn corpus_terms_come_back_from_a_written_store() {
        let mut s = Store::new();
        let mut terms = vec![];
        for (_, r, _) in corpus::requests(50) {
            for d in &r.definitions {
                terms.push(Term::clone(&d.r#type));
                terms.push(Term::clone(&d.value));
            }
            terms.push(r.term);
            terms.push(r.r#type);
        }
        // a term the kernel refuses for its numerals is not stored
        terms.retain(|t| intern(&mut Store::new(), t).is_ok());
        let ids: Vec<Id> = terms.iter().map(|t| intern(&mut s, t).unwrap()).collect();
        let bytes = s.write();
        let n = bytes.len();
        let f = Arc::new(Frozen::open(Bytes::from(bytes), 0..n).unwrap());
        let back = Store::over(f);
        for (t, id) in terms.iter().zip(ids) {
            assert_eq!(unfold(&back, id).as_ref(), Some(t));
        }
    }
}
