//! The laws of `==` that proof search reads (`logic.hole.laws`).
//!
//! A relation's dictionary in scope (a bound's: `PartialEquiv`, `Equiv` or
//! `ExactEquiv` of a type parameter) carries its laws as fields. At each
//! hole the walk names each law field of each such dictionary in scope as
//! a law entry, `$law.{member}.{x}`, bound by a `let` around the proof
//! found ([`entries`]). Search then reads the entries ([`Laws`]): three
//! rules turn known facts into more facts, and three prove an `==` goal,
//! each one step.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk, shift, unshift};
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;
use std::collections::{BTreeMap, BTreeSet};

use super::order::Item;
use super::search::prop_of;
use super::term::{
    Along, Tm, app, eq_at, head_const, konst, negation, pi, replace, spine, tm, visit,
};

const PARTIAL: &str = "foundation::logical::PartialEquiv.interface";
const EQUIV: &str = "foundation::logical::Equiv.interface";
const EXACT: &str = "foundation::logical::ExactEquiv.interface";

/// The prefix of a law entry's name.
pub(super) const LAW: &str = "$law.";

/// The law members of each relation trait's interface, by field position,
/// and how many fields the interface has.
fn members(interface: &str) -> Option<(&'static [(usize, &'static str)], usize)> {
    Some(match interface {
        PARTIAL => (&[(1, "symm"), (2, "trans")], 3),
        EQUIV => (&[(0, "refl")], 1),
        EXACT => (&[(0, "exact")], 1),
        _ => return None,
    })
}

/// A law's name, proposition and proof.
pub(super) type Entry = (String, Tm, Tm);

/// A law entry for each law field of `x : a`, where that is a relation's
/// dictionary, the field projected from it. They depend on `x` and `a`
/// alone, so they hold wherever `x` is in scope.
pub(super) fn entries(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    x: &str,
    a: &c::LogicalTy,
) -> Vec<Entry> {
    if x.starts_with(LAW) {
        return vec![];
    }
    let Some((name, _, params)) = prop_of(a).and_then(|ty| spine(st, ty)) else {
        return vec![];
    };
    if members(name).is_none() {
        return vec![];
    }
    let (name, dict) = (name.to_owned(), mk::var(st, x));
    law_fields(k, st, &[], x, &name, &params, dict)
}

/// The core name of each relation trait, by its interface.
fn trait_of(interface: &str) -> &str {
    interface.strip_suffix(".interface").unwrap_or(interface)
}

/// The law entries of each relation an `==` at a concrete type names in
/// `goal` or in `l` (an implementation's `equiv`, applied): each law field
/// of the witness of each relation trait that type implements, stated at
/// that relation as written (`logic.hole.laws`).
pub(super) fn concrete_entries(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Vec<Entry> {
    let mut atoms: Vec<(Tm, Tm)> = vec![];
    for p in l.iter().filter_map(|(_, a)| prop_of(a)).chain([goal]) {
        relations(st, p, &mut atoms);
    }
    let mut out = vec![];
    if atoms.is_empty() {
        return out;
    }
    // the kernel under the relations `l` holds on its type variables, so
    // that a type written over them finds its implementation at them
    let (scope, named) = held_relations(st, l);
    let scoped;
    let k = if scope.is_empty() {
        k
    } else {
        scoped = k.scoped(k.scope.iter().cloned().chain(scope).collect());
        &scoped
    };
    let rename =
        |st: &mut Store, t: Tm| named.iter().fold(t, |t, &(x, y)| replace_term(st, t, x, y));
    let witness = |st: &mut Store, x: Tm, interface: &str| {
        let w = k.logical_witness(st, x, trait_of(interface))?;
        Some(rename(st, w))
    };
    for (n, (r, a)) in atoms.into_iter().enumerate() {
        let Some((x, _)) = k.type_of(st, l, &a) else {
            continue;
        };
        let Some(pe) = witness(st, x, PARTIAL) else {
            continue;
        };
        // the relation the witness defines, which must be the one written
        let Some(defined) = literal_field(st, pe, PARTIAL, 0) else {
            continue;
        };
        if !k.same(st, l, &defined, &r) {
            continue;
        }
        // the terms the witnesses spell as the program writes them: the
        // relation's arguments, its type as `a` is declared
        let mut written: Vec<(Tm, Tm)> = match (mk::spine(st, defined), mk::spine(st, r)) {
            ((f, xs), (g, ys))
                if head_const(st, f).is_some()
                    && head_const(st, f) == head_const(st, g)
                    && xs.len() == ys.len() =>
            {
                xs.into_iter().zip(ys).filter(|(x, y)| x != y).collect()
            }
            _ => vec![],
        };
        written.push((defined, r));
        let ty = match declared(st, l, a) {
            Some(t) => t,
            None => {
                let t = k.written_type(st, x, trait_of(PARTIAL));
                rename(st, t)
            }
        };
        written.push((x, ty));
        // the largest first, a term the smaller ones are parts of
        written.sort_by_key(|(x, _)| std::cmp::Reverse(size(st, *x)));
        for interface in [PARTIAL, EQUIV, EXACT] {
            let w = if interface == PARTIAL {
                Some(pe)
            } else {
                witness(st, x, interface)
            };
            // a witness that names a definition not yet admitted, its own
            // member among them, gives no laws (`logic.hole.laws`)
            let Some(w) = w.filter(|w| k.type_of(st, l, w).is_some()) else {
                continue;
            };
            let name = format!(
                "$c{n}.{}",
                interface.rsplit("::").next().unwrap_or(interface)
            );
            for (e, prop, proof) in literal_entries(k, st, l, &name, interface, w) {
                let mut prop = read_projections(st, prop, &mut FxMap::default());
                for &(x, y) in &written {
                    prop = replace_term(st, prop, x, y);
                }
                out.push((e, prop, proof));
            }
        }
    }
    out
}

/// The type variables `l` holds relation dictionaries for, each as a type
/// parameter bounded by those relations, and how the terms the kernel
/// writes for such a parameter (its model, and each bound's dictionary)
/// are named in `l`.
fn held_relations(
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> (Vec<c::TyParam>, Vec<(Tm, Tm)>) {
    let mut scope: Vec<c::TyParam> = vec![];
    let mut named = vec![];
    for (d, a) in l {
        let Some((interface, _, args)) = prop_of(a).and_then(|ty| spine(st, ty)) else {
            continue;
        };
        if members(interface).is_none() {
            continue;
        }
        let interface = interface.to_owned();
        // the type, then the dictionaries of the relation's supertraits
        let Some(&ty) = args.first() else { continue };
        let View::Var { x } = st.tm_view(ty) else {
            continue;
        };
        let x = st.name(x).to_owned();
        let bound = trait_of(&interface);
        let at = scope.iter().position(|q| q.name == x).unwrap_or_else(|| {
            named.push((mk::var(st, &c::kernel::model_name(&x)), ty));
            scope.push(c::TyParam {
                name: x.clone(),
                r#const: false,
                bounds: vec![],
                maybe_linear: true,
                copy: false,
                phantom: false,
                maybe_foreign: false,
            });
            scope.len() - 1
        });
        if scope[at].bounds.iter().all(|b| b.r#trait != bound) {
            scope[at].bounds.push(c::Bound::new(bound));
            named.push((
                mk::var(st, &c::kernel::dict_name(&x, bound)),
                mk::var(st, d),
            ));
        }
    }
    (scope, named)
}

/// The parameters and the fields of the written dictionary `dict` of the
/// interface `name`.
fn literal(st: &Store, dict: Tm, name: &str) -> Option<(Vec<Tm>, Vec<Tm>)> {
    let (_, count) = members(name)?;
    let (f, _, mut params) = spine(st, dict)?;
    if f.strip_suffix(".mk") != Some(name) {
        return None;
    }
    let fields = params.split_off(params.len().checked_sub(count)?);
    Some((params, fields))
}

/// The field `at` of the written dictionary `dict` of the interface `name`.
fn literal_field(st: &Store, dict: Tm, name: &str, at: usize) -> Option<Tm> {
    literal(st, dict, name)?.1.get(at).copied()
}

/// The law entries of the written dictionary `dict` of the interface
/// `name`, at the parameters it is written with.
fn literal_entries(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &str,
    name: &str,
    dict: Tm,
) -> Vec<Entry> {
    match literal(st, dict, name) {
        Some((params, _)) => law_fields(k, st, l, x, name, &params, dict),
        None => vec![],
    }
}

/// The number of nodes of `t` written out, as far as a `u64` counts.
fn size(st: &Store, t: Tm) -> u64 {
    fn go(st: &Store, t: Tm, memo: &mut FxMap<Tm, u64>) -> u64 {
        if let Some(&n) = memo.get(&t) {
            return n;
        }
        let n = match st.tm_view(t) {
            View::App { f: a, a: b }
            | View::Pi { domain: a, body: b }
            | View::Lam { domain: a, body: b } => {
                let (a, b) = (go(st, a, memo), go(st, b, memo));
                a.saturating_add(b).saturating_add(1)
            }
            _ => 1,
        };
        memo.insert(t, n);
        n
    }
    go(st, t, &mut FxMap::default())
}

/// Each relation `R` applied as `R a b` in `t`, an implementation's
/// `equiv` (not a dictionary's field), with `a`, each where it names none
/// of `t`'s binders.
fn relations(st: &mut Store, t: Tm, out: &mut Vec<(Tm, Tm)>) {
    let mut found: Vec<(Tm, Tm, u32)> = vec![];
    visit(st, t, &mut |u, depth| {
        if let Some((r, a, _)) = binary(st, u)
            && head_const(st, r).is_some_and(|name| name.ends_with("::equiv"))
        {
            found.push((r, a, depth));
        }
        !matches!(
            st.tm_view(u),
            View::App { .. } | View::Pi { .. } | View::Lam { .. }
        )
    });
    for (r, a, depth) in found {
        if let (Some(r), Some(a)) = (unshift(st, r, depth), unshift(st, a, depth))
            && !out.iter().any(|(s, _)| *s == r)
        {
            out.push((r, a));
        }
    }
}

/// `t` with each `from` replaced by `to`, but for those inside a value.
fn replace_term(st: &mut Store, t: Tm, from: Tm, to: Tm) -> Tm {
    let mut targets: Vec<Tm> = vec![from];
    replace(st, t, &|_, _| false, &mut |st, u, depth| {
        while targets.len() <= depth as usize {
            let next = shift(st, from, targets.len() as u32);
            targets.push(next);
        }
        if u == targets[depth as usize] {
            return Some(shift(st, to, depth));
        }
        match st.tm_view(u) {
            View::App { .. } | View::Pi { .. } | View::Lam { .. } | View::ShapeTy { .. } => None,
            _ => Some(u),
        }
    })
}

/// The law entries of `dict`, of the relation trait's interface `name` at
/// `params`.
fn law_fields(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &str,
    name: &str,
    params: &[Tm],
    dict: Tm,
) -> Vec<Entry> {
    let mut out = vec![];
    let Some((laws, count)) = members(name) else {
        return out;
    };
    let Some(fields) = fields(k, st, l, name, params).filter(|f| f.len() == count) else {
        return out;
    };
    for &(at, member) in laws {
        let proof = project(st, name, params, &fields, at, dict);
        let prop = field_type(st, name, params, &fields, at, dict);
        out.push((format!("{LAW}{member}.{x}"), prop, proof));
    }
    out
}

/// The types of the fields of the interface `name` at `params`, each over
/// the fields before it, from its one constructor's type.
fn fields(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    name: &str,
    params: &[Tm],
) -> Option<Vec<Tm>> {
    let ctor = konst(st, &format!("{name}.mk"));
    let (mut ty, _) = k.type_of(st, l, &ctor)?;
    for p in params {
        let (_, body) = pi(st, ty)?;
        ty = instantiate(st, body, *p);
    }
    let mut out = vec![];
    while let Some((domain, body)) = pi(st, ty) {
        out.push(domain);
        ty = body;
    }
    Some(out)
}

/// Whether the field `at` of a relation's interface holds a proof: every
/// field but `PartialEquiv`'s relation itself.
fn proof_field(name: &str, at: usize) -> bool {
    !(name == PARTIAL && at == 0)
}

/// The type of the field `at` of `dict`, its earlier fields projected
/// from `dict`.
fn field_type(st: &mut Store, name: &str, params: &[Tm], fields: &[Tm], at: usize, dict: Tm) -> Tm {
    // the field's type is under one binder per earlier field, the last
    // innermost
    let mut ty = fields[at];
    for j in (0..at).rev() {
        let earlier = project(st, name, params, fields, j, dict);
        ty = instantiate(st, ty, earlier);
    }
    ty
}

/// The field `at` of `dict` by the interface's recursor, whose one minor
/// premise returns that field (as [`super::logic::project_field`] builds
/// it over named fields).
fn project(st: &mut Store, name: &str, params: &[Tm], fields: &[Tm], at: usize, dict: Tm) -> Tm {
    let mut minor = mk::bound(st, (fields.len() - 1 - at) as u32);
    for domain in fields.iter().rev() {
        minor = mk::lam(st, *domain, minor);
    }
    let interface = konst(st, name);
    let whole = mk::apps(st, interface, params.iter().copied());
    let under: Vec<Tm> = params.iter().map(|p| shift(st, *p, 1)).collect();
    let bound = mk::bound(st, 0);
    let body = field_type(st, name, &under, fields, at, bound);
    let motive = mk::lam(st, whole, body);
    let level = if proof_field(name, at) { 0 } else { 1 };
    let rec = mk::c(st, &format!("{name}.rec"), &[level]);
    mk::apps(st, rec, params.iter().copied().chain([motive, minor, dict]))
}

/// The law entries in scope, by relation (`logic.hole.laws`), each the
/// variable that proves it.
#[derive(Default)]
pub(super) struct Laws {
    /// `exact: Π a b. R a b -> a = b`: the entry, `R` and the type.
    exact: Vec<(Tm, Tm, Tm)>,
    /// `refl: Π a. R a a`.
    refl: Vec<(Tm, Tm, Tm)>,
    /// `symm: Π a b. R a b -> R b a`.
    symm: Vec<(Tm, Tm)>,
    /// `trans: Π a b c. R a b -> R b c -> R a c`.
    trans: Vec<(Tm, Tm)>,
}

/// `f a b` as `(f, a, b)`.
fn binary(st: &Store, t: Tm) -> Option<(Tm, Tm, Tm)> {
    let (f, b) = app(st, t)?;
    let (f, a) = app(st, f)?;
    Some((f, a, b))
}

/// `Π x: X. body`, each domain and the innermost body.
fn pis(st: &Store, mut t: Tm) -> (Vec<Tm>, Tm) {
    let mut out = vec![];
    while let Some((domain, body)) = pi(st, t) {
        out.push(domain);
        t = body;
    }
    (out, t)
}

/// `R`, read from `R #i #j` under `under` binders: none of its own
/// variables bound there.
fn relation_at(st: &mut Store, t: Tm, i: u32, j: u32, under: u32) -> Option<Tm> {
    let (r, a, b) = binary(st, t)?;
    if st.tm_view(a) != (View::Bound { i }) || st.tm_view(b) != (View::Bound { i: j }) {
        return None;
    }
    unshift(st, r, under)
}

impl Laws {
    /// The law entries of `l`, each read from its proposition.
    pub(super) fn of(st: &mut Store, l: &[(String, c::LogicalTy)]) -> Laws {
        let mut out = Laws::default();
        for (x, a) in l {
            let Some(member) = x.strip_prefix(LAW).and_then(|r| r.split('.').next()) else {
                continue;
            };
            let Some(ty) = prop_of(a) else {
                continue;
            };
            let (domains, body) = pis(st, ty);
            let x = mk::var(st, x);
            match (member, &domains[..]) {
                ("exact", &[t, _, h]) => {
                    if let Some(r) = relation_at(st, h, 1, 0, 2)
                        && eq_at(st, body).is_some()
                    {
                        out.exact.push((x, r, t));
                    }
                }
                ("refl", &[t]) => {
                    if let Some(r) = relation_at(st, body, 0, 0, 1) {
                        out.refl.push((x, r, t));
                    }
                }
                ("symm", &[_, _, h]) => {
                    if let Some(r) = relation_at(st, h, 1, 0, 2) {
                        out.symm.push((x, r));
                    }
                }
                ("trans", &[_, _, _, h, _]) => {
                    if let Some(r) = relation_at(st, h, 2, 1, 3) {
                        out.trans.push((x, r));
                    }
                }
                _ => {}
            }
        }
        out
    }

    pub(super) fn is_empty(&self) -> bool {
        self.exact.is_empty()
            && self.refl.is_empty()
            && self.symm.is_empty()
            && self.trans.is_empty()
    }

    /// Whether a goal rule can apply to `goal`: it is `R a b` for a
    /// relation `R` whose laws these are.
    pub(super) fn concerns(&self, st: &Store, goal: Tm) -> bool {
        let Some((r, _, _)) = binary(st, goal) else {
            return false;
        };
        self.refl.iter().any(|(_, s, _)| *s == r)
            || self.symm.iter().any(|(_, s)| *s == r)
            || self.trans.iter().any(|(_, s)| *s == r)
    }

    /// The facts one known fact `(p, t)` gives by the laws: `a === b`
    /// from `a == b` and `!(a == b)` from `!(a === b)` by `exact`, and
    /// `!(a === b)` from `!(a == b)` by `refl`.
    pub(super) fn facts_of(&self, st: &mut Store, (p, t): (Tm, Tm), out: &mut Vec<(Tm, Tm)>) {
        if let Some((r, a, b)) = binary(st, t) {
            for &(e, er, ty) in &self.exact {
                if er == r {
                    let proof = tm!(st, [e a b p]);
                    out.push((proof, tm!(st, ["Eq" @[1] ty a b])));
                }
            }
        }
        let Some(negated) = negation(st, t) else {
            return;
        };
        // `!(a === b)`, a proof `p`: `fun r: R a b => p (exact a b r)`
        if let Some((_, [ty, a, b])) = eq_at(st, negated) {
            for &(e, r, ety) in &self.exact {
                if ety == ty {
                    let rab = tm!(st, [r a b]);
                    let [p, a, b] = [p, a, b].map(|t| shift(st, t, 1));
                    let proof = tm!(st, [fun rab [p [e a b {0}]]]);
                    out.push((proof, tm!(st, [pi rab ["False"]])));
                }
            }
        }
        // `!(a == b)`: `fun q: a = b => p (cast (refl a) along q)`
        if let Some((r, a, b)) = binary(st, negated) {
            for &(e, er, ty) in &self.refl {
                if er == r {
                    let eq = tm!(st, ["Eq" @[1] ty a b]);
                    let q = mk::bound(st, 0);
                    let [p, ty, r, a, b] = [p, ty, r, a, b].map(|t| shift(st, t, 1));
                    let along = related(st, e, r, Along::new(ty, a, b, q));
                    let proof = tm!(st, [fun eq [p along]]);
                    out.push((proof, tm!(st, [pi eq ["False"]])));
                }
            }
        }
    }

    /// A proof of the goal `R x y` by one law step from the facts
    /// `known`: `symm` of `R y x`, `trans` of two facts that meet, each
    /// in either direction, or `refl` at a proof of `x === y` that
    /// `equal` finds.
    pub(super) fn goal(
        &self,
        st: &mut Store,
        goal: Tm,
        known: &[(Tm, Tm)],
        equal: &mut dyn FnMut(&mut Store, Tm) -> Option<Tm>,
    ) -> Option<Tm> {
        let (r, x, y) = binary(st, goal)?;
        let fact = |st: &mut Store, a: Tm, b: Tm| {
            let want = tm!(st, [r a b]);
            known.iter().find(|(_, t)| *t == want).map(|(p, _)| *p)
        };
        let symm = self.symm.iter().find(|(_, s)| *s == r).map(|(e, _)| *e);
        let turned = |st: &mut Store, a: Tm, b: Tm| {
            let e = symm?;
            let back = fact(st, b, a)?;
            Some(tm!(st, [e b a back]))
        };
        if let Some(p) = turned(st, x, y) {
            return Some(p);
        }
        // `R a b` from a fact in either direction
        let either = |st: &mut Store, a: Tm, b: Tm| fact(st, a, b).or_else(|| turned(st, a, b));
        if let Some(&(e, _)) = self.trans.iter().find(|(_, s)| *s == r) {
            // a middle term: one end of a fact about `x`
            for (_, t) in known {
                let Some((_, a, b)) = binary(st, *t).filter(|(tr, _, _)| *tr == r) else {
                    continue;
                };
                let m = if a == x {
                    b
                } else if b == x {
                    a
                } else {
                    continue;
                };
                if m == x || m == y {
                    continue;
                }
                if let (Some(h1), Some(h2)) = (either(st, x, m), either(st, m, y)) {
                    return Some(tm!(st, [e x m y h1 h2]));
                }
            }
        }
        for &(e, er, ty) in &self.refl {
            if er != r {
                continue;
            }
            let eq = tm!(st, ["Eq" @[1] ty x y]);
            if let Some(q) = equal(st, eq) {
                return Some(related(st, e, r, Along::new(ty, x, y, q)));
            }
        }
        None
    }
}

/// `R a b` along `a = b`, from `R a a` by the entry `refl`.
fn related(st: &mut Store, refl: Tm, r: Tm, eq: Along) -> Tm {
    let a = eq.t;
    let body = {
        let [r, a] = [r, a].map(|t| shift(st, t, 2));
        tm!(st, [r a {1}])
    };
    let at_a = mk::app(st, refl, a);
    eq.forward(st, body, at_a)
}

/// The members of the implementations of the equivalence traits, grouped
/// by the type they are for, each group with the relations its
/// `PartialEquiv` implementation defines: a definition that names one of
/// those relations is admitted after the group's members where it can be,
/// so that the search finds the laws at that type (`logic.hole.laws`).
pub(super) fn law_groups(st: &Store, impls: &[&c::Impl]) -> Vec<(Vec<String>, Vec<String>)> {
    let mut groups: Vec<(String, Vec<String>, Vec<String>)> = vec![];
    for m in impls {
        if ![PARTIAL, EQUIV, EXACT]
            .iter()
            .any(|i| trait_of(i) == m.r#trait)
        {
            continue;
        }
        // the head, its parameters named by position
        let sigma: Vec<(String, c::Ty)> = m
            .type_params
            .iter()
            .enumerate()
            .map(|(i, q)| {
                let named = c::TyParam {
                    name: format!("${i}"),
                    ..q.clone()
                };
                (q.name.clone(), named.arg())
            })
            .collect();
        let key = format!("{:?}", m.ty.subst_types(&sigma));
        let members: Vec<String> = c::terms::constants(st, m.witness.0)
            .into_iter()
            .filter(|n| n.contains("::"))
            .map(str::to_owned)
            .collect();
        let relations: Vec<String> = if m.r#trait == trait_of(PARTIAL) {
            members
                .iter()
                .filter(|n| n.ends_with("::equiv"))
                .cloned()
                .collect()
        } else {
            vec![]
        };
        match groups.iter_mut().find(|(k, ..)| *k == key) {
            Some((_, ms, rs)) => {
                ms.extend(members);
                rs.extend(relations);
            }
            None => groups.push((key, members, relations)),
        }
    }
    groups
        .into_iter()
        .filter(|(_, _, rs)| !rs.is_empty())
        .map(|(_, ms, rs)| (ms, rs))
        .collect()
}

/// Adds the members of each law group to the uses of a definition that names
/// the group's relation, outside the group, where the member does not itself
/// come to use that definition.
pub(super) fn order_after_laws<'a>(
    items: &mut [Item<'a>],
    groups: &'a [(Vec<String>, Vec<String>)],
) {
    if groups.is_empty() {
        return;
    }
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        index.extend(item.names.iter().map(|&n| (n, i)));
    }
    // whether the item `from` comes to use a name of the item `to`
    let reaches = |items: &[Item<'_>], from: usize, to: usize| {
        let mut seen = BTreeSet::new();
        let mut stack = vec![from];
        while let Some(i) = stack.pop() {
            if i == to {
                return true;
            }
            if seen.insert(i) {
                stack.extend(items[i].uses.iter().filter_map(|u| index.get(u)));
            }
        }
        false
    };
    for i in 0..items.len() {
        for (members, relations) in groups {
            let Item { names, uses } = &items[i];
            if members.iter().any(|m| names.contains(&m.as_str()))
                || !relations.iter().any(|r| uses.contains(r.as_str()))
            {
                continue;
            }
            for m in members {
                let Some(&j) = index.get(m.as_str()) else {
                    continue;
                };
                if !items[i].uses.contains(m.as_str()) && !reaches(items, j, i) {
                    items[i].uses.insert(m);
                }
            }
        }
    }
}

/// `t` with each projection of a written dictionary of a relation trait,
/// `I.rec P motive minor (I.mk P fields) args`, read as the field it
/// projects, `minor fields args` reduced: the laws of a concrete type then
/// state its relation as the search sees it written.
fn read_projections(st: &mut Store, t: Tm, memo: &mut FxMap<Tm, Tm>) -> Tm {
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let made = match st.tm_view(t) {
        View::App { f, a } => {
            let (f, a) = (read_projections(st, f, memo), read_projections(st, a, memo));
            mk::app(st, f, a)
        }
        View::Pi { domain, body } => {
            let domain = read_projections(st, domain, memo);
            let body = read_projections(st, body, memo);
            mk::pi(st, domain, body)
        }
        View::Lam { domain, body } => {
            let domain = read_projections(st, domain, memo);
            let body = read_projections(st, body, memo);
            mk::lam(st, domain, body)
        }
        _ => t,
    };
    let r = projected(st, made).unwrap_or(made);
    memo.insert(t, r);
    r
}

/// The field that `t` projects from a written dictionary of a relation
/// trait, applied to the arguments `t` has after the dictionary.
fn projected(st: &mut Store, t: Tm) -> Option<Tm> {
    let (name, _, args) = spine(st, t)?;
    let interface = name.strip_suffix(".rec")?;
    members(interface)?;
    // the interface's parameters: those its constructor takes before its fields
    let (major, fields) = args
        .iter()
        .enumerate()
        .find_map(|(i, a)| Some((i, literal(st, *a, interface)?.1)))?;
    if major < 2 {
        return None;
    }
    let mut out = args[major - 1];
    for f in fields {
        let View::Lam { body, .. } = st.tm_view(out) else {
            return None;
        };
        out = instantiate(st, body, f);
    }
    for a in &args[major + 1..] {
        out = match st.tm_view(out) {
            View::Lam { body, .. } => instantiate(st, body, *a),
            _ => mk::app(st, out, *a),
        };
    }
    Some(out)
}

/// The type `l` declares `a` at, when `a` is a variable of it.
fn declared(st: &mut Store, l: &[(String, c::LogicalTy)], a: Tm) -> Option<Tm> {
    match c::kernel::lookup(l.iter().rev(), mk::as_var(st, a)?)? {
        c::LogicalTy::Ty { r#type } => Some(*r#type),
        c::LogicalTy::Snap { s } => Some(c::Shape::as_type(st, Some(*s))),
        _ => None,
    }
}
