//! Core terms in the store lowered to terms of the proof kernel in the same
//! store (`Kernel.lower` in the Lean model).
//!
//! A kernel term is a Core term already: lowering changes only Core's own
//! nodes and variables. So a part with neither ([`Info`]) is its own
//! lowering, whatever binders it sits under, and is passed over without a
//! look inside. A variable becomes the index of the binder its name
//! names, which depends on how many binders it is under: parts with
//! variables but no Core node are lowered once for each depth they occur
//! at. A Core node is lowered as the tree lowering does it, from its tree.
//!
//! [`Info`]: proverb_store::terms::Info

use super::kernel::{lower, var_index};
use super::terms::{Terms, TmId, View};
use super::{LogicalTy, Shape};
use crate::layered::LayeredVec;
use crate::proof_kernel::Inductive;
use crate::proof_kernel::stored;
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store};

/// What lowering needs to know besides the term: the program's inductive
/// types, the logical context, and the names of the binders the term is
/// under, outermost first.
pub struct Scope<'a> {
    pub inds: &'a LayeredVec<Inductive>,
    pub l: &'a [(String, LogicalTy)],
    pub names: &'a [String],
}

/// `t` lowered to a kernel term, in `st`.
pub fn lower_id(st: &mut Store, scope: &Scope, t: TmId) -> Result<Id, String> {
    let mut memo = FxMap::default();
    let mut bound = vec![];
    go(st, scope, &mut bound, &mut memo, t)
}

fn go(
    st: &mut Store,
    scope: &Scope,
    bound: &mut Vec<Option<Shape>>,
    memo: &mut FxMap<(Id, u32), Id>,
    t: TmId,
) -> Result<Id, String> {
    let info = st.info(t.0);
    if !info.has_var() && !info.has_core() {
        return Ok(t.0);
    }
    let depth = bound.len() as u32;
    let key = (t.0, depth);
    if !info.has_core()
        && let Some(&r) = memo.get(&key)
    {
        return Ok(r);
    }
    let r = match st.tm_view(t) {
        View::Var { x } => {
            let i = var_index(scope.names, depth, st.name(x))?;
            st.bound(i)
        }
        View::App { f, a } => {
            let (f, a) = (
                go(st, scope, bound, memo, f)?,
                go(st, scope, bound, memo, a)?,
            );
            st.app(f, a)
        }
        View::Lam { domain, body } => {
            let d = go(st, scope, bound, memo, domain)?;
            let b = under(st, scope, bound, memo, domain, body)?;
            st.lam(d, b)
        }
        View::Pi { domain, body } => {
            let d = go(st, scope, bound, memo, domain)?;
            let b = under(st, scope, bound, memo, domain, body)?;
            st.pi(d, b)
        }
        View::LetE { ty, value, body } => {
            let t2 = go(st, scope, bound, memo, ty)?;
            let v = go(st, scope, bound, memo, value)?;
            let b = under(st, scope, bound, memo, ty, body)?;
            st.let_e(t2, v, b)
        }
        _ => {
            // a Core node: lowered as the tree lowering does it
            let k = lower(st, scope.inds, scope.l, scope.names, bound, t)?;
            stored::intern(st, &k)?
        }
    };
    if !info.has_core() {
        memo.insert(key, r);
    }
    Ok(r)
}

/// `body` under a binder of type `domain`, whose snapshot shape it is when
/// `domain` is a snapshot type.
fn under(
    st: &mut Store,
    scope: &Scope,
    bound: &mut Vec<Option<Shape>>,
    memo: &mut FxMap<(Id, u32), Id>,
    domain: TmId,
    body: TmId,
) -> Result<Id, String> {
    let shape = match st.tm_view(domain) {
        View::ShapeTy { s } => Some(s),
        _ => None,
    };
    bound.push(shape);
    let r = go(st, scope, bound, memo, body);
    bound.pop();
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::terms::intern;

    #[test]
    fn stored_lowering_preserves_shadowing_and_binder_depth() {
        use crate::chapter13::terms::mk;
        let mut st = Store::new();
        let names = ["x".to_owned(), "y".to_owned(), "x".to_owned()];
        let x = mk::var(&mut st, "x");
        let y = mk::var(&mut st, "y");
        let local = mk::bound(&mut st, 0);
        let app = mk::apps(&mut st, x, [y, local]);
        let lam = mk::lam(&mut st, y, app);
        let pi = mk::pi(&mut st, x, lam);
        let term = mk::let_e(&mut st, y, x, pi);
        let scope = Scope {
            inds: &LayeredVec::new(),
            l: &[],
            names: &names,
        };
        let expected = lower(&st, scope.inds, &[], &names, &[], term).unwrap();
        let got = lower_id(&mut st, &scope, term).unwrap();
        assert_eq!(stored::unfold(&st, got), Some(expected));
        let missing = Scope {
            names: &[],
            ..scope
        };
        assert!(lower_id(&mut st, &missing, term).is_err());
    }

    /// Lowering in the store gives what lowering to a kernel tree gives, on
    /// every corpus term, its variables taken as binders.
    #[test]
    fn lowering_in_the_store_agrees_with_the_tree_lowering() {
        let terms = crate::chapter13::terms::corpus_terms_for_tests();
        let mut st = Store::new();
        let (mut agreed, mut refused) = (0, 0);
        for t in &terms {
            let id = intern(&mut st, t).unwrap();
            let names = std::cell::RefCell::new(vec![]);
            let _ = id.any_var(&st, &|x| {
                names.borrow_mut().push(x.to_string());
                false
            });
            let names = names.into_inner();
            let scope = Scope {
                inds: &LayeredVec::new(),
                l: &[],
                names: &names,
            };
            let want = lower(&st, &LayeredVec::new(), &[], &names, &[], id);
            let have = lower_id(&mut st, &scope, id);
            match (want, have) {
                (Ok(w), Ok(h)) => {
                    assert_eq!(stored::unfold(&st, h).as_ref(), Some(&w), "{t:?}");
                    agreed += 1;
                }
                (Err(w), Err(h)) => {
                    assert_eq!(w, h);
                    refused += 1;
                }
                (w, h) => panic!("tree {w:?}, store {h:?}: {t:?}"),
            }
        }
        assert!(agreed > 1000, "agreed {agreed}, refused {refused}");
    }
}
