//! The scope of a hole as the search for it reads it: its large proofs set
//! aside, and each value written one way.
//!
//! A value can have a proof as a part: the value of `xs[i]` is
//! `List.get xs i h`, with the proof `h` that `i` is in range, and every
//! later fact on that value has it too. The search reads and checks parts of
//! the scope again at each step, and one proof that an earlier search found
//! can be larger than all the rest of the scope. No step looks into a proof,
//! and the kernel takes two proofs of one proposition as the same, so in the
//! scope that is searched each such proof is a variable. The proof that is found then has
//! the ones it uses as local definitions.
//!
//! The steps of the search look for a term as it is written, and only
//! conversion tells that two ways to write one value are the same:
//!
//! - a fact on `p` read after `p.x = v` names the field `x` of `p` with `x`
//!   assigned, which is `v`;
//! - the contract of a generic function writes the model of an `Option<R>` as
//!   cases, each with the model of `R` that its caller gives, which at
//!   `Option<u32>` is what the caller itself writes.
//!
//! In the searched scope the field of a written value is that field's value,
//! and a model is as the scope writes it first.

use super::search::{modeled, same, written_fields};
use super::term::{Tm, head_const, lets};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{self, ShapeView, Terms, TmId, TmIds, View, mk};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, tag};

/// A proof of no more than this many nodes stays where it is.
const LARGE: usize = 64;

/// A scope and a goal in which each large proof is a variable and each value
/// is written one way.
pub(super) struct SetAside {
    pub(super) scope: Vec<(String, c::LogicalTy)>,
    pub(super) goal: c::LogicalTy,
    /// Each variable with its proposition and its proof, where the
    /// proposition may name the variables before it.
    proofs: Vec<(String, Tm, Tm)>,
}

impl SetAside {
    /// The scope `l` and the goal `a` with their large proofs set aside and
    /// their values written one way; `None` where that changes nothing.
    pub(super) fn of(
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<SetAside> {
        let walk = Walk::over(k, st, l, a);
        if !walk.fields {
            return walk.set_aside(st, a);
        }
        let memo = &mut FxMap::default();
        let read = &mut |st: &mut Store, t: Tm| written_fields(k.snaps(), st, t, memo);
        let l: Vec<_> = l
            .iter()
            .map(|(x, b)| (x.clone(), entry(st, b, read)))
            .collect();
        let a = entry(st, a, read);
        let aside = Walk::over(k, st, &l, &a).set_aside(st, &a);
        Some(aside.unwrap_or(SetAside {
            scope: l,
            goal: a,
            proofs: vec![],
        }))
    }

    /// The proof `p` of the goal, found in the scope, where the proofs were.
    pub(super) fn restore(self, st: &mut Store, p: Tm) -> Option<Tm> {
        lets(st, p, &self.proofs)
    }
}

/// Whether `f` accepts one of the terms of `a`.
pub(super) fn parts_of(a: &c::LogicalTy, f: &mut dyn FnMut(Tm) -> bool) -> bool {
    match a {
        c::LogicalTy::Ty { r#type } => f(*r#type),
        c::LogicalTy::Defined { r#type, value } => f(*value) || parts_of(r#type, f),
        c::LogicalTy::Snap { .. } | c::LogicalTy::None => false,
    }
}

/// `a` with each of its terms `t` replaced by `f(t)`.
pub(super) fn entry(
    st: &mut Store,
    a: &c::LogicalTy,
    f: &mut dyn FnMut(&mut Store, Tm) -> Tm,
) -> c::LogicalTy {
    match a {
        c::LogicalTy::Ty { r#type } => c::LogicalTy::Ty {
            r#type: f(st, *r#type),
        },
        c::LogicalTy::Defined { r#type, value } => c::LogicalTy::Defined {
            r#type: std::sync::Arc::new(entry(st, r#type, f)),
            value: f(st, *value),
        },
        c::LogicalTy::Snap { .. } | c::LogicalTy::None => a.clone(),
    }
}

struct Walk<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [(String, c::LogicalTy)],
    /// How many entries of `l` come before the one that is read: its proofs
    /// are typed under those, as they were for every hole before.
    before: usize,
    /// The nodes of a term as a tree.
    sizes: FxMap<Id, usize>,
    /// Whether a term reads a field of a value that is written out.
    fields: bool,
    /// Each value whose model the scope or the goal has, with the ways it is
    /// written there, in order.
    models: FxMap<Tm, Vec<Tm>>,
    /// A model that is not as the scope writes it first, with that one.
    first: FxMap<Tm, Tm>,
    /// A term as it stands in the searched scope.
    read: FxMap<Tm, Tm>,
    proofs: Vec<(String, Tm, Tm)>,
}

impl<'a, 'k> Walk<'a, 'k> {
    /// A walk of the scope `l` and the goal `a`, with their terms measured.
    fn over(
        k: &'a c::kernel::Kernel<'k>,
        st: &Store,
        l: &'a [(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Self {
        let mut walk = Walk {
            k,
            l,
            before: 0,
            sizes: FxMap::default(),
            fields: false,
            models: FxMap::default(),
            first: FxMap::default(),
            read: FxMap::default(),
            proofs: vec![],
        };
        for a in l.iter().map(|(_, b)| b).chain([a]) {
            walk.measure(st, a);
        }
        walk
    }

    /// The scope and the goal `a` that were measured, with their large proofs
    /// set aside and their models written one way; `None` where that changes
    /// nothing.
    fn set_aside(mut self, st: &mut Store, a: &c::LogicalTy) -> Option<SetAside> {
        self.compare_models(st);
        let mut scope = Vec::with_capacity(self.l.len());
        for (i, (x, b)) in self.l.iter().enumerate() {
            self.before = i;
            let b = self.searched(st, b, &mut scope);
            scope.push((x.clone(), b));
        }
        self.before = self.l.len();
        let goal = self.searched(st, a, &mut scope);
        (!self.proofs.is_empty() || !self.first.is_empty()).then_some(SetAside {
            scope,
            goal,
            proofs: self.proofs,
        })
    }

    /// `a` as it stands in the searched `scope`, after the variables of the
    /// proofs that it is the first to have.
    fn searched(
        &mut self,
        st: &mut Store,
        a: &c::LogicalTy,
        scope: &mut Vec<(String, c::LogicalTy)>,
    ) -> c::LogicalTy {
        let before = self.proofs.len();
        let a = entry(st, a, &mut |st, t| self.term(st, t));
        for (x, prop, _) in &self.proofs[before..] {
            let s = st.shape(ShapeView::Proof { prop: *prop });
            scope.push((x.clone(), c::LogicalTy::Snap { s }));
        }
        a
    }

    fn measure(&mut self, st: &Store, a: &c::LogicalTy) {
        match a {
            c::LogicalTy::Ty { r#type } => {
                self.size(st, r#type.0);
            }
            c::LogicalTy::Defined { r#type, value } => {
                self.measure(st, r#type);
                self.size(st, value.0);
            }
            c::LogicalTy::Snap { .. } | c::LogicalTy::None => {}
        }
    }

    /// Finds the models that are written in more than one way. Of all the
    /// terms with cases on one value, only those with a type of one name are
    /// compared: a test for a variant is a `Bool`, and no model of the enum.
    fn compare_models(&mut self, st: &mut Store) {
        for ways in std::mem::take(&mut self.models).into_values() {
            for (i, &t) in ways.iter().enumerate().skip(1) {
                let first = ways[..i].iter().copied().find(|&u| {
                    !self.first.contains_key(&u)
                        && model_type(st, u) == model_type(st, t)
                        && same(self.k, st, self.l, u, t)
                });
                if let Some(first) = first {
                    self.first.insert(t, first);
                }
            }
        }
    }

    /// The nodes of `id`. The first time, its models are noted, and whether
    /// it reads a field of a written value.
    fn size(&mut self, st: &Store, id: Id) -> usize {
        if let Some(n) = self.sizes.get(&id) {
            return *n;
        }
        let tag = |id| st.form(id).map(|(tag, _)| tag);
        if matches!(tag(id), Some(tag::MODEL | tag::CASES))
            && st.info(id).closed()
            && let Some(value) = modeled(st, TmId(id))
        {
            self.models.entry(value).or_default().push(TmId(id));
        }
        if tag(id) == Some(tag::FIELD)
            && let View::Field { t, .. } = st.tm_view(TmId(id))
        {
            self.fields |= matches!(tag(t.0), Some(tag::RECORD | tag::SET_FIELD));
        }
        let mut n = 1usize;
        st.children(id, &mut |x| n = n.saturating_add(self.size(st, x)));
        self.sizes.insert(id, n);
        n
    }

    /// `t` with its large proofs set aside and its models as they are
    /// written first.
    fn term(&mut self, st: &mut Store, t: Tm) -> Tm {
        if self.size(st, t.0) <= LARGE && self.first.is_empty() {
            return t;
        }
        if let Some(u) = self.read.get(&t) {
            return *u;
        }
        if let Some(&first) = self.first.get(&t) {
            let out = self.term(st, first);
            self.read.insert(t, out);
            return out;
        }
        let out = match st.tm_view(t) {
            View::App { f, args } => {
                let f = self.term(st, f);
                let args = st.args_items(args).into_iter();
                let args: TmIds = args.map(|a| self.argument(st, a)).collect();
                mk::apps(st, f, args)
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
            return self.term(st, t);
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
        let Some((prop, 0)) = self.k.known_type_of(st, &self.l[..self.before], &t) else {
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

/// The name of the type of a model, as the model gives it.
fn model_type(st: &Store, t: Tm) -> Option<&str> {
    let of = match st.tm_view(t) {
        View::Model { r, .. } => r,
        View::Cases { r, .. } => match st.tm_view(r) {
            View::Lam { body, .. } => body,
            _ => return None,
        },
        _ => return None,
    };
    head_const(st, of)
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
