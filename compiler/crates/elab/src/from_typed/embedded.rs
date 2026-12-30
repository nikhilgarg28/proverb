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

use super::readings::{Entry, Scoped, walked};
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
    pub(super) scope: Vec<Entry>,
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
        l: &[Entry],
        a: &c::LogicalTy,
    ) -> Option<SetAside> {
        if let Ok(aside) = walked(k, st, |st, kept| Walk::new(k, l, kept).set_aside(st, a)) {
            return aside;
        }
        let memo = &mut FxMap::default();
        let read = &mut |st: &mut Store, t: Tm| written_fields(k.snaps(), st, t, memo);
        let l: Vec<_> = l
            .iter()
            .map(|(x, b)| (x.clone(), entry(st, b, read)))
            .collect();
        let a = entry(st, a, read);
        let kept = &mut Walked::default();
        let aside = Walk::new(k, &l, kept).set_aside(st, &a).ok().flatten();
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

/// What a walk of a scope found, kept for the next scope: two in a row share
/// most of their entries, and what is found at one depends on it and on those
/// before it.
#[derive(Default)]
pub(super) struct Walked {
    entries: Vec<Entry>,
    /// Before each entry, how much there was of `scope`, `proofs` and
    /// `models`.
    before: Vec<[usize; 3]>,
    /// The searched scope.
    scope: Vec<Entry>,
    proofs: Vec<(String, Tm, Tm)>,
    /// Each model that the scope has, after the value that it is of, in the
    /// order in which they are written there.
    models: Vec<(Tm, Tm)>,
    /// The nodes of a term as a tree.
    sizes: Scoped<Id, usize>,
    /// A model that is not as the scope writes it first, with that one.
    first: Scoped<Tm, Tm>,
    /// A term as it stands in the searched scope.
    read: Scoped<Tm, Tm>,
}

impl Walked {
    /// Forgets what was found after the first `len` entries.
    fn leave(&mut self, len: usize) {
        if let Some(&[scope, proofs, models]) = self.before.get(len) {
            self.scope.truncate(scope);
            self.proofs.truncate(proofs);
            self.models.truncate(models);
        }
        self.before.truncate(len);
        self.entries.truncate(len);
        self.sizes.leave(len);
        self.first.leave(len);
        self.read.leave(len);
    }
}

/// A term reads a field of a value that is written out.
struct ReadsField;

struct Walk<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [Entry],
    kept: &'a mut Walked,
    /// The nodes of terms that the walk made, which are not in the scope.
    made: FxMap<Id, usize>,
}

impl<'a, 'k> Walk<'a, 'k> {
    fn new(k: &'a c::kernel::Kernel<'k>, l: &'a [Entry], kept: &'a mut Walked) -> Self {
        let made = FxMap::default();
        Walk { k, l, kept, made }
    }

    /// The scope and the goal `a` with their large proofs set aside and their
    /// models written one way; `None` where that changes nothing.
    fn set_aside(
        mut self,
        st: &mut Store,
        a: &c::LogicalTy,
    ) -> Result<Option<SetAside>, ReadsField> {
        let shared = self.kept.entries.iter().zip(self.l);
        let shared = shared.take_while(|(a, b)| a == b).count();
        self.kept.leave(shared);
        for (x, b) in &self.l[shared..] {
            let searched = self.searched(st, b)?;
            self.kept.scope.push((x.clone(), searched));
            self.kept.entries.push((x.clone(), b.clone()));
        }
        let goal = self.searched(st, a)?;
        let kept = &*self.kept;
        let aside = (!kept.proofs.is_empty() || !kept.first.is_empty()).then(|| SetAside {
            scope: kept.scope.clone(),
            goal,
            proofs: kept.proofs.clone(),
        });
        self.kept.leave(self.l.len());
        Ok(aside)
    }

    /// `a`, the next entry or the goal, as it stands in the searched scope,
    /// after the variables of the proofs that it is the first to have.
    fn searched(&mut self, st: &mut Store, a: &c::LogicalTy) -> Result<c::LogicalTy, ReadsField> {
        let kept = &mut *self.kept;
        let before = [kept.scope.len(), kept.proofs.len(), kept.models.len()];
        kept.before.push(before);
        let [_, proofs, models] = before;
        if self.measure(st, a) {
            self.kept.leave(self.kept.entries.len());
            return Err(ReadsField);
        }
        self.compare_models(st, models);
        let a = entry(st, a, &mut |st, t| self.term(st, t));
        for (x, prop, _) in &self.kept.proofs[proofs..] {
            let s = st.shape(ShapeView::Proof { prop: *prop });
            let of = c::LogicalTy::Snap { s };
            self.kept.scope.push((x.clone(), of));
        }
        Ok(a)
    }

    /// How long the scope is with the entry that is read: what is found there
    /// goes with it.
    fn len(&self) -> usize {
        self.kept.before.len()
    }

    /// Measures the terms of `a`, and says whether one reads a field of a
    /// written value.
    fn measure(&mut self, st: &Store, a: &c::LogicalTy) -> bool {
        let mut fields = false;
        match a {
            c::LogicalTy::Ty { r#type } => {
                self.size(st, r#type.0, &mut fields);
            }
            c::LogicalTy::Defined { r#type, value } => {
                fields = self.measure(st, r#type);
                self.size(st, value.0, &mut fields);
            }
            c::LogicalTy::Snap { .. } | c::LogicalTy::None => {}
        }
        fields
    }

    /// Finds the models from the `from`th on that are written in another way
    /// before. Of all the terms with cases on one value, only those with a
    /// type of one name are compared: a test for a variant is a `Bool`, and
    /// no model of the enum.
    fn compare_models(&mut self, st: &mut Store, from: usize) {
        for i in from..self.kept.models.len() {
            let (value, t) = self.kept.models[i];
            let first = self.kept.models[..i].iter().find(|&&(of, u)| {
                of == value
                    && self.kept.first.get(u).is_none()
                    && model_type(st, u) == model_type(st, t)
                    && same(self.k, st, self.l, u, t)
            });
            if let Some(&(_, first)) = first {
                let len = self.len();
                self.kept.first.insert(len, t, first);
            }
        }
    }

    /// The nodes of `id`. The first time, its models are noted, and in
    /// `fields` whether it reads a field of a written value.
    fn size(&mut self, st: &Store, id: Id, fields: &mut bool) -> usize {
        if let Some(n) = self.kept.sizes.get(id) {
            return n;
        }
        let tag = |id| st.form(id).map(|(tag, _)| tag);
        if matches!(tag(id), Some(tag::MODEL | tag::CASES))
            && st.info(id).closed()
            && let Some(value) = modeled(st, TmId(id))
        {
            self.kept.models.push((value, TmId(id)));
        }
        if tag(id) == Some(tag::FIELD)
            && let View::Field { t, .. } = st.tm_view(TmId(id))
        {
            *fields |= matches!(tag(t.0), Some(tag::RECORD | tag::SET_FIELD));
        }
        let mut n = 1usize;
        st.children(id, &mut |x| n = n.saturating_add(self.size(st, x, fields)));
        self.kept.sizes.insert(self.len(), id, n);
        n
    }

    /// Whether `t` has more nodes than may stay.
    fn large(&mut self, st: &Store, t: Tm) -> bool {
        fn nodes(st: &Store, id: Id, made: &mut FxMap<Id, usize>) -> usize {
            if let Some(n) = made.get(&id) {
                return *n;
            }
            let mut n = 1usize;
            st.children(id, &mut |x| n = n.saturating_add(nodes(st, x, made)));
            made.insert(id, n);
            n
        }
        let measured = self.kept.sizes.get(t.0);
        measured.unwrap_or_else(|| nodes(st, t.0, &mut self.made)) > LARGE
    }

    fn keep(&mut self, t: Tm, read: Tm) -> Tm {
        self.kept.read.insert(self.len(), t, read);
        read
    }

    /// `t` with its large proofs set aside and its models as they are
    /// written first.
    fn term(&mut self, st: &mut Store, t: Tm) -> Tm {
        if !self.large(st, t) && self.kept.first.is_empty() {
            return t;
        }
        if let Some(u) = self.kept.read.get(t) {
            return u;
        }
        if let Some(first) = self.kept.first.get(t) {
            let out = self.term(st, first);
            return self.keep(t, out);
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
        self.keep(t, out)
    }

    /// The argument `t` of an application: its variable, where it is a large
    /// proof that names nothing bound outside it. A proof that names no local
    /// stays: a goal without variables is one to compute. An `Eq.refl x` stays
    /// too: it is large only where `x` is, and the search knows an `if` or a
    /// match in logic by that argument.
    fn argument(&mut self, st: &mut Store, t: Tm) -> Tm {
        if !self.large(st, t) {
            return self.term(st, t);
        }
        if let Some(u) = self.kept.read.get(t) {
            return u;
        }
        if head_const(st, t) == Some("Eq.refl") {
            return self.term(st, t);
        }
        let info = st.info(t.0);
        if !info.has_var() || !info.closed() || info.has_hole() || info.has_now() {
            return self.term(st, t);
        }
        let Some((prop, 0)) = self
            .k
            .known_type_of(st, &self.l[..self.kept.entries.len()], &t)
        else {
            return self.term(st, t);
        };
        let prop = self.term(st, prop);
        let known = self.kept.proofs.iter().find(|(_, a, _)| *a == prop);
        let x = match known {
            Some((x, ..)) => x.clone(),
            None => {
                let x = format!("$embedded{}", self.kept.proofs.len());
                self.kept.proofs.push((x.clone(), prop, t));
                x
            }
        };
        let u = terms::mk::var(st, &x);
        self.keep(t, u)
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

    /// Scopes that differ in some entries, asked one after another and each of
    /// a new kernel: what one had set aside is not in the next.
    #[test]
    fn a_scope_is_walked_as_if_it_were_the_first() {
        let st = &mut c::new_store();
        let kept = c::kernel::Kernel::new(st, c::prelude());
        let nat = prop(mk::c(st, "Nat", &[]));
        let [x, y] = ["x", "y"].map(|x| mk::var(st, x));
        let mut large = |t: Tm| {
            let h = proof(st, t, 20);
            prop(on(st, t, h))
        };
        let [of_x, of_y] = [large(x), large(y)];
        let small = prop(same(st, x));
        let scope = |facts: &[(&str, &c::LogicalTy)]| -> Vec<Entry> {
            let values = [("x", &nat), ("y", &nat)];
            let entries = values.iter().chain(facts);
            entries
                .map(|(x, a)| (x.to_string(), (*a).clone()))
                .collect()
        };
        let asked = [
            (scope(&[("h", &of_x)]), &of_y),
            (scope(&[("h", &of_x), ("i", &of_y)]), &small),
            (scope(&[("h", &of_y), ("i", &of_x)]), &small),
            (scope(&[("h", &of_y)]), &of_y),
            (scope(&[("h", &small)]), &small),
            (scope(&[]), &of_x),
        ];
        for (l, goal) in asked {
            let new = c::kernel::Kernel::new(st, c::prelude());
            let [again, first] = [&kept, &new].map(|k| {
                let aside = SetAside::of(k, st, &l, goal);
                aside.map(|s| (s.scope, s.goal, s.proofs))
            });
            assert_eq!(again, first);
            assert_eq!(
                first.is_some(),
                l.iter().any(|(_, a)| *a != small && *a != nat) || *goal != small
            );
        }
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
