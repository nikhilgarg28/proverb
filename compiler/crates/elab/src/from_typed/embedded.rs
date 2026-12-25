//! The large proofs inside the facts of a scope, set aside while a hole is
//! searched for.
//!
//! A value can have a proof as a part: the value of `xs[i]` is
//! `List.get xs i h`, with the proof `h` that `i` is in range, and every
//! later fact on that value has it too. The search reads and checks parts of
//! the scope again at each step, and one proof that an earlier search found
//! can be larger than all the rest of the scope. No step looks into a proof,
//! and the kernel takes two proofs of one proposition as the same, so in the
//! scope that is searched each such proof is a variable. The proof that is found then has
//! the ones it uses as local definitions.

use super::term::{Tm, head_const, lets};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{self, ShapeView, Terms, View};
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
    proofs: Vec<(String, Tm, Tm)>,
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
    pub(super) fn restore(self, st: &mut Store, p: Tm) -> Option<Tm> {
        lets(st, p, &self.proofs)
    }
}

struct Walk<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [(String, c::LogicalTy)],
    /// The nodes of a term as a tree.
    sizes: FxMap<Id, usize>,
    /// A term with its proofs set aside.
    read: FxMap<Tm, Tm>,
    proofs: Vec<(String, Tm, Tm)>,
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
    fn term(&mut self, st: &mut Store, t: Tm) -> Tm {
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
                let part = &mut |st: &mut Store, x: Tm, _: bool| {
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
    /// stays: a goal without variables is one to compute. An `Eq.refl x` stays
    /// too: it is large only where `x` is, and the search knows an `if` or a
    /// match in logic by that argument.
    fn argument(&mut self, st: &mut Store, t: Tm) -> Tm {
        if self.size(st, t.0) <= LARGE {
            return t;
        }
        if let Some(u) = self.read.get(&t) {
            return *u;
        }
        if head_const(st, t) == Some("Eq.refl") {
            return self.term(st, t);
        }
        let info = st.info(t.0);
        if !info.has_var() || !info.closed() || info.has_hole() || info.has_now() {
            return self.term(st, t);
        }
        let Some((prop, 0)) = self.k.known_type_of(st, self.l, &t) else {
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
    use super::super::search::{has_type, prop};
    use super::super::term::tm;
    use super::*;
    use terms::mk;

    /// `x = x`.
    fn same(st: &mut Store, x: Tm) -> Tm {
        tm!(st, ["Eq" @[1] ["Nat"] x x])
    }

    /// A proof of `x = x` in so many steps, none of which does anything.
    fn proof(st: &mut Store, x: Tm, steps: usize) -> Tm {
        let eq = same(st, x);
        let refl = tm!(st, ["Eq.refl" @[1] ["Nat"] x]);
        (0..steps).fold(refl, |h, _| tm!(st, [[fun eq {0}] h]))
    }

    /// A proposition with the proof `h` of `x = x` as a part.
    fn on(st: &mut Store, x: Tm, h: Tm) -> Tm {
        let one = mk::nat(st, 1);
        let (eq, body) = (same(st, x), same(st, one));
        tm!(st, [[fun eq body] h])
    }

    #[test]
    fn a_large_proof_is_one_variable_in_every_fact_and_comes_back() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let x = mk::var(st, "x");
        let of_steps = |st: &mut Store, steps| {
            let h = proof(st, x, steps);
            prop(on(st, x, h))
        };
        let l = vec![
            ("x".into(), prop(mk::c(st, "Nat", &[]))),
            ("h".into(), of_steps(st, 20)),
        ];
        // another proof of the same, which is as good
        let goal = of_steps(st, 30);
        let aside = SetAside::of(&k, st, &l, &goal).expect("two large proofs");
        let names: Vec<_> = aside.scope.iter().map(|(x, _)| x.as_str()).collect();
        assert_eq!(names, ["x", "$embedded0", "h"]);
        let (embedded, h) = (mk::var(st, "$embedded0"), mk::var(st, "h"));
        let read = on(st, x, embedded);
        assert_eq!(aside.goal, prop(read));
        assert_eq!(aside.scope[2].1, aside.goal);
        assert!(has_type(&k, st, &aside.scope, h, &aside.goal));
        // a proof that names the variable has its proof as a definition
        let found = tm!(st, [[fun read h] h]);
        let restored = aside.restore(st, found).expect("no capture");
        assert!(matches!(st.tm_view(restored), View::LetE { .. }));
        assert!(has_type(&k, st, &l, restored, &goal));
    }

    /// The condition of an `if` in logic can be as large as any term, and the
    /// proof of `c = c` that the `if` ends with is what tells it from others.
    #[test]
    fn the_equation_of_a_logical_if_stays_and_a_proof_in_its_condition_does_not() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let x = mk::var(st, "x");
        let large = (0..LARGE).fold(x, |n, _| tm!(st, ["Nat.succ" n]));
        let refl = |st: &mut Store, x: Tm| tm!(st, ["Eq.refl" @[1] ["Nat"] x]);
        let l = vec![("x".into(), prop(mk::c(st, "Nat", &[])))];
        let equation = refl(st, large);
        let goal = prop(on(st, large, equation));
        assert!(SetAside::of(&k, st, &l, &goal).is_none());
        let (h, eq) = (proof(st, x, 20), same(st, x));
        let condition = tm!(st, [[fun eq large] h]);
        let equation = refl(st, condition);
        let goal = prop(on(st, large, equation));
        let aside = SetAside::of(&k, st, &l, &goal).expect("the proof in the condition");
        let embedded = mk::var(st, "$embedded0");
        let condition = tm!(st, [[fun eq large] embedded]);
        let equation = refl(st, condition);
        assert_eq!(aside.goal, prop(on(st, large, equation)));
    }

    #[test]
    fn a_small_proof_and_one_that_names_no_local_stay() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let l = vec![("x".into(), prop(mk::c(st, "Nat", &[])))];
        for (x, steps) in [(mk::var(st, "x"), 1), (mk::nat(st, 3), 20)] {
            let h = proof(st, x, steps);
            let goal = prop(on(st, x, h));
            assert!(SetAside::of(&k, st, &l, &goal).is_none(), "{steps} steps");
        }
    }
}
