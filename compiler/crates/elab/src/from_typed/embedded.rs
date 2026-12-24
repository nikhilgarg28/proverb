//! The large proofs inside the facts of a scope, set aside while a hole is
//! searched for.
//!
//! A value can have a proof as a part: the value of `xs[i]` is
//! `List.get xs i h`, with the proof `h` that `i` is in range, and every
//! later fact on that value has it too. The search reads each fact as a tree
//! at each step, and one proof that an earlier search found can be larger
//! than all the rest of the scope. No step looks into a proof, and the kernel
//! takes two proofs of one proposition as the same, so in the scope that is
//! searched each such proof is a variable. The proof that is found then has
//! the ones it uses as local definitions.

use super::binding;
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{self, ShapeView, Terms, TmId, View};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store};

/// A proof of no more than this many nodes stays where it is.
const LARGE: usize = 64;

/// A scope and a goal in which each large proof is a variable.
pub(super) struct SetAside {
    pub(super) scope: Vec<(String, c::LogicalTy)>,
    pub(super) goal: c::LogicalTy,
    /// Each variable with its proposition and its proof, where the
    /// proposition may name the variables before it.
    proofs: Vec<(String, TmId, TmId)>,
}

impl SetAside {
    /// The scope `l` and the goal `a` with their large proofs set aside;
    /// `None` where there are none.
    pub(super) fn of(
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<SetAside> {
        let mut walk = Walk {
            k,
            l,
            sizes: FxMap::default(),
            read: FxMap::default(),
            proofs: vec![],
        };
        let mut scope = Vec::with_capacity(l.len());
        for (x, b) in l {
            let before = walk.proofs.len();
            let b = walk.entry(st, b);
            walk.declare(st, before, &mut scope);
            scope.push((x.clone(), b));
        }
        let before = walk.proofs.len();
        let goal = walk.entry(st, a);
        walk.declare(st, before, &mut scope);
        (!walk.proofs.is_empty()).then_some(SetAside {
            scope,
            goal,
            proofs: walk.proofs,
        })
    }

    /// The proof `p` of the goal, found in the scope, where the proofs were.
    pub(super) fn restore(self, st: &Store, p: c::TmTree) -> Option<c::TmTree> {
        let tree = |t| c::tree::tree(st, t);
        let used = self.proofs.into_iter();
        binding::lets(p, used.map(|(x, a, h)| (x, tree(a), tree(h))).collect())
    }
}

struct Walk<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [(String, c::LogicalTy)],
    /// The nodes of a term as a tree.
    sizes: FxMap<Id, usize>,
    /// A term with its proofs set aside.
    read: FxMap<TmId, TmId>,
    proofs: Vec<(String, TmId, TmId)>,
}

impl Walk<'_, '_> {
    /// The variables found since there were `before`, in `scope`.
    fn declare(&self, st: &mut Store, before: usize, scope: &mut Vec<(String, c::LogicalTy)>) {
        for (x, prop, _) in &self.proofs[before..] {
            let s = st.shape(ShapeView::Proof { prop: *prop });
            scope.push((x.clone(), c::LogicalTy::Snap { s }));
        }
    }

    fn entry(&mut self, st: &mut Store, a: &c::LogicalTy) -> c::LogicalTy {
        match a {
            c::LogicalTy::Ty { r#type } => c::LogicalTy::Ty {
                r#type: self.term(st, *r#type),
            },
            c::LogicalTy::Defined { r#type, value } => c::LogicalTy::Defined {
                r#type: std::sync::Arc::new(self.entry(st, r#type)),
                value: self.term(st, *value),
            },
            c::LogicalTy::Snap { .. } | c::LogicalTy::None => a.clone(),
        }
    }

    fn size(&mut self, st: &Store, id: Id) -> usize {
        if let Some(n) = self.sizes.get(&id) {
            return *n;
        }
        let mut n = 1usize;
        st.children(id, &mut |x| n = n.saturating_add(self.size(st, x)));
        self.sizes.insert(id, n);
        n
    }

    /// `t` with its large proofs set aside.
    fn term(&mut self, st: &mut Store, t: TmId) -> TmId {
        if self.size(st, t.0) <= LARGE {
            return t;
        }
        if let Some(u) = self.read.get(&t) {
            return *u;
        }
        let out = match st.tm_view(t) {
            View::App { f, a } => {
                let f = self.term(st, f);
                let a = self.argument(st, a);
                st.tm(View::App { f, a })
            }
            _ => {
                let part = &mut |st: &mut Store, x: TmId, _: bool| {
                    Ok::<_, std::convert::Infallible>(self.term(st, x))
                };
                terms::map_children(st, t, part).unwrap_or_else(|never| match never {})
            }
        };
        self.read.insert(t, out);
        out
    }

    /// The argument `t` of an application: its variable, where it is a large
    /// proof that names nothing bound outside it. A proof that names no local
    /// stays: a goal without variables is one to compute.
    fn argument(&mut self, st: &mut Store, t: TmId) -> TmId {
        if self.size(st, t.0) <= LARGE {
            return t;
        }
        if let Some(u) = self.read.get(&t) {
            return *u;
        }
        let info = st.info(t.0);
        if !info.has_var() || !info.closed() || info.has_hole() || info.has_now() {
            return self.term(st, t);
        }
        let Some((prop, 0)) = self.k.type_of(st, self.l, &t) else {
            return self.term(st, t);
        };
        let prop = self.term(st, prop);
        let known = self.proofs.iter().find(|(_, a, _)| *a == prop);
        let x = match known {
            Some((x, ..)) => x.clone(),
            None => {
                let x = format!("$embedded{}", self.proofs.len());
                self.proofs.push((x.clone(), prop, t));
                x
            }
        };
        let u = terms::mk::var(st, &x);
        self.read.insert(t, u);
        u
    }
}

#[cfg(test)]
mod tests {
    use super::super::search::has_type;
    use super::*;
    use c::TmTree as T;
    use c::tree::{app, apps, bound, eq, lam, nat, var};

    fn konst(name: &str) -> T {
        c::tree::c(name, &[])
    }

    /// `x = x`.
    fn same(x: &T) -> T {
        eq(konst("Nat"), x.clone(), x.clone())
    }

    /// A proof of `x = x` in so many steps, none of which does anything.
    fn proof(x: &T, steps: usize) -> T {
        let refl = apps(c::tree::c("Eq.refl", &[1]), [konst("Nat"), x.clone()]);
        (0..steps).fold(refl, |h, _| app(lam(same(x), bound(0)), h))
    }

    /// A proposition with the proof `h` of `x = x` as a part.
    fn on(x: &T, h: T) -> T {
        app(lam(same(x), same(&nat(1))), h)
    }

    fn prop(st: &mut Store, t: &T) -> c::LogicalTy {
        c::LogicalTy::Ty {
            r#type: c::tree::id(st, t),
        }
    }

    #[test]
    fn a_large_proof_is_one_variable_in_every_fact_and_comes_back() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let x = var("x");
        let l = vec![
            ("x".into(), prop(st, &konst("Nat"))),
            ("h".into(), prop(st, &on(&x, proof(&x, 20)))),
        ];
        // another proof of the same, which is as good
        let goal = prop(st, &on(&x, proof(&x, 30)));
        let aside = SetAside::of(&k, st, &l, &goal).expect("two large proofs");
        let names: Vec<_> = aside.scope.iter().map(|(x, _)| x.as_str()).collect();
        assert_eq!(names, ["x", "$embedded0", "h"]);
        let read = on(&x, var("$embedded0"));
        assert_eq!(aside.goal, prop(st, &read));
        assert_eq!(aside.scope[2].1, aside.goal);
        assert!(has_type(&k, st, &aside.scope, &var("h"), &aside.goal));
        // a proof that names the variable has its proof as a definition
        let found = app(lam(read, var("h")), var("h"));
        let restored = aside.restore(st, found).expect("no capture");
        assert!(matches!(&restored, T::LetE { .. }));
        assert!(has_type(&k, st, &l, &restored, &goal));
    }

    #[test]
    fn a_small_proof_and_one_that_names_no_local_stay() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let l = vec![("x".into(), prop(st, &konst("Nat")))];
        for (x, steps) in [(var("x"), 1), (nat(3), 20)] {
            let goal = prop(st, &on(&x, proof(&x, steps)));
            assert!(SetAside::of(&k, st, &l, &goal).is_none(), "{x:?}");
        }
    }
}
