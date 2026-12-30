//! The laws of `==` that proof search reads (`logic.hole.laws`).
//!
//! A relation's dictionary in scope (a bound's: `PartialEquiv`, `Equiv` or
//! `ExactEquiv` of a type parameter) carries its laws as fields. At each
//! hole the walk names each law field of each such dictionary in scope as
//! a law entry, `$law.{member}.{x}`, bound by a `let` around the proof
//! found ([`entries`]). Search then reads the entries ([`Laws`]): three
//! rules turn known facts into more facts, and three prove an `==` goal,
//! each one step.

mod bytes;
pub(super) use bytes::validity;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::Relations;
use proverb_core::chapter13::terms::{Terms, TmIds, View, instantiate, mk, shift, unshift};
use proverb_core::proof_kernel::Definition;
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;
use std::collections::{BTreeMap, BTreeSet};

use super::order::Item;
use super::search::prop_of;
use super::term::{Along, Tm, arity, eq_at, head_const, konst, negation, pi, spine, tm, visit};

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

/// The relations of `program` and of the definitions `more`, each with its
/// laws, as the witnesses of the equivalence traits' implementations give
/// them: an implementation's own, or the definition that stands for one
/// (`{implementation}.witness`).
pub(super) fn relations<'a>(
    st: &mut Store,
    program: &'a c::Program,
    more: impl IntoIterator<Item = &'a Definition>,
) -> Relations {
    let mut out = Relations::default();
    for m in program.impls.iter() {
        if [PARTIAL, EQUIV, EXACT, bytes::INTO, bytes::FROM, bytes::TRY]
            .contains(&format!("{}.interface", m.r#trait).as_str())
        {
            relation_of(st, program, m.witness, &mut out);
        }
    }
    for d in program.definitions.iter().chain(more) {
        // Index the derived numeric rule by its conclusion. Its type is
        // checked again at use, just like that of a dictionary member.
        if let Some(local) = d.name.rsplit("::").next()
            && local.starts_with("ProverbComparison")
            && local
                .split('#')
                .next()
                .is_some_and(|n| n.ends_with("ValidTag"))
            && let Ok(id) = d.r#type.intern(st)
            && let (_, result) = pis(st, c::terms::TmId(id))
            && let Some(valid) = head_const(st, result)
            && valid.ends_with("::valid")
        {
            out.entry(valid.to_owned())
                .or_default()
                .laws
                .push(("valid_tag", d.name.clone()));
        }
        if d.name.ends_with(".witness")
            && let Ok(id) = d.value.intern(st)
        {
            relation_of(st, program, c::terms::TmId(id), &mut out);
        }
    }
    out
}

/// Adds to `out` what the witness `w`, open or a function of what it is
/// open over, gives of the relation it is about.
fn relation_of(st: &Store, program: &c::Program, mut w: Tm, out: &mut Relations) {
    while let View::Lam { body, .. } = st.tm_view(w) {
        w = body;
    }
    let Some(interface) = head_const(st, w).and_then(|f| f.strip_suffix(".mk")) else {
        return;
    };
    if matches!(interface, bytes::INTO | bytes::FROM | bytes::TRY) {
        bytes::record(st, program, out, interface, w);
        return;
    }
    let Some((laws, _)) = members(interface) else {
        return;
    };
    let Some((params, fields)) = literal(st, w, interface) else {
        return;
    };
    let relation = match (interface, &params[..], &fields[..]) {
        (PARTIAL, _, [equiv, ..]) => Some(*equiv),
        (_, [_, partial], _) => literal_field(st, *partial, PARTIAL, 0),
        _ => None,
    };
    let Some((name, _, args)) = relation.and_then(|r| spine(st, r)) else {
        return;
    };
    let found = out.entry(name.to_owned()).or_default();
    found.generics = args.len();
    for &(at, member) in laws {
        if let Some(law) = head_const(st, fields[at])
            && found.laws.iter().all(|(m, _)| *m != member)
        {
            found.laws.push((member, law.to_owned()));
        }
    }
}

/// How deep the evidence that a law asks for is built: an `Option` of an
/// `Option` takes one step for each.
const DEPTH: u32 = 16;

/// Relation applications in the prefix a hole shares with the next
/// one. Keep the first occurrence, in context order, just as for a
/// single goal. Evidence and the types of the operands depend on the
/// entire current context and are looked up anew.
#[derive(Default)]
pub(super) struct Applications {
    atoms: Vec<(Tm, Tm)>,
    ends: Vec<usize>,
}

impl Applications {
    pub(super) fn truncate(&mut self, len: usize) {
        self.ends.truncate(len);
        self.atoms.truncate(self.ends.last().copied().unwrap_or(0));
    }

    fn collect(
        &mut self,
        st: &mut Store,
        known: &Relations,
        l: &[(String, c::LogicalTy)],
        goal: Tm,
    ) -> Vec<(Tm, Tm)> {
        for (_, a) in &l[self.ends.len()..] {
            if let Some(p) = prop_of(a) {
                applied(st, known, p, &mut self.atoms);
            }
            self.ends.push(self.atoms.len());
        }
        let mut atoms = self.atoms.clone();
        applied(st, known, goal, &mut atoms);
        atoms
    }

    /// The law entries of each implementation's relation that `goal` or `l`
    /// applies (`logic.hole.laws`), stated at that relation as written.
    pub(super) fn entries(
        &mut self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        goal: Tm,
    ) -> Vec<Entry> {
        let known = k.relations(|p| relations(st, p, []));
        if known.is_empty() {
            return vec![];
        }
        let atoms = self.collect(st, &known, l, goal);
        let known = Known { k, l, all: &known };
        let mut out = vec![];
        for (n, (r, a)) in atoms.into_iter().enumerate() {
            let name = head_const(st, r).expect("the name of a relation");
            for (member, _) in &known.all[name].laws {
                let Some((x, proof)) = known.law(st, r, member, DEPTH) else {
                    continue;
                };
                // the type of the values as the program declares it
                let x = declared(st, l, a).unwrap_or(x);
                let Some(prop) = statement(st, member, x, r) else {
                    continue;
                };
                out.push((format!("{LAW}{member}.$c{n}"), prop, proof));
            }
        }
        out
    }
}

/// The law `member` of the relation `r` on values of the type `x`.
fn statement(st: &mut Store, member: &str, x: Tm, r: Tm) -> Option<Tm> {
    // `r` has no free index: it reads the same under any binder
    let at = |st: &mut Store, a: u32, b: u32| {
        let (a, b) = (mk::bound(st, a), mk::bound(st, b));
        mk::apps(st, r, [a, b])
    };
    let (values, held, end) = match member {
        "refl" => (1, vec![], at(st, 0, 0)),
        "symm" => (2, vec![at(st, 1, 0)], at(st, 1, 2)),
        "trans" => (3, vec![at(st, 2, 1), at(st, 2, 1)], at(st, 4, 2)),
        "exact" => {
            let (a, b) = (mk::bound(st, 2), mk::bound(st, 1));
            let eq = mk::c(st, "Eq", &[1]);
            let same = mk::apps(st, eq, [x, a, b]);
            (2, vec![at(st, 1, 0)], same)
        }
        _ => return None,
    };
    let domains = std::iter::repeat_n(x, values).chain(held);
    let domains: Vec<Tm> = domains.collect();
    let over = |t, d: Tm| mk::pi(st, d, t);
    Some(domains.into_iter().rev().fold(end, over))
}

/// What the laws of a relation are looked up in: the relations known, and
/// the context `l` whose dictionaries meet the bounds of a type parameter.
struct Known<'a, 'p> {
    k: &'a c::kernel::Kernel<'p>,
    l: &'a [(String, c::LogicalTy)],
    all: &'a Relations,
}

impl Known<'_, '_> {
    /// The type of the values of the relation `r`, and the proof of its law
    /// `member`: the law's definition at the generic arguments `r` is
    /// written with, and at the evidence for what else it asks. One not yet
    /// admitted, as inside the implementation that gives it, is no law.
    fn law(&self, st: &mut Store, r: Tm, member: &str, depth: u32) -> Option<(Tm, Tm)> {
        let (name, _, args) = spine(st, r)?;
        let name = name.to_owned();
        let (_, law) = self
            .all
            .get(&name)?
            .laws
            .iter()
            .find(|(m, _)| *m == member)?;
        let law = konst(st, law);
        let (ty, _) = self.k.type_of(st, self.l, &law)?;
        let (domains, end) = pis(st, ty);
        // the binders of the law itself, after the generic ones, and how
        // many of them come before the first `a == b`
        let (own, before) = match member {
            "refl" => (1, 1),
            "symm" | "exact" => (3, 2),
            "trans" => (5, 3),
            _ => return None,
        };
        let generics = domains.len().checked_sub(own)?;
        let under = generics + before;
        // what `r` is written with says what the law is taken at
        let mut at: Vec<Option<Tm>> = vec![None; generics];
        let places = if args.is_empty() {
            TmIds::new()
        } else {
            let stated = domains.get(under).copied().unwrap_or(end);
            let stated = read_projections(st, stated, &mut FxMap::default());
            let (stated, ..) = binary(st, stated)?;
            let (f, _, places) = spine(st, stated)?;
            if f != name || places.len() != args.len() {
                return None;
            }
            places
        };
        for (place, arg) in places.into_iter().zip(args) {
            if let View::Bound { i } = st.tm_view(place)
                && let Some(j) = under.checked_sub(1 + i as usize)
                && let Some(slot) = at.get_mut(j)
            {
                slot.get_or_insert(arg);
            }
        }
        let mut values: Vec<Tm> = vec![];
        for (j, value) in at.into_iter().enumerate() {
            let value = match value {
                Some(v) => v,
                None => {
                    let asked = instantiate_all(st, domains[j], &values);
                    self.evidence(st, asked, depth.checked_sub(1)?)?
                }
            };
            values.push(value);
        }
        let x = instantiate_all(st, domains[generics], &values);
        Some((x, mk::apps(st, law, values)))
    }

    /// A dictionary of the type `asked`: one in scope, or an interface's
    /// constructor at the evidence for each of its fields, which are the
    /// laws of the relation it is about or its supertraits' dictionaries.
    fn evidence(&self, st: &mut Store, asked: Tm, depth: u32) -> Option<Tm> {
        let (name, _, params) = spine(st, asked)?;
        let name = name.to_owned();
        let interface = name.ends_with(".interface");
        for (x, a) in self.l.iter().rev().filter(|_| interface) {
            if let Some(t) = prop_of(a)
                && head_const(st, t) == Some(&name)
                && (t == asked || self.k.same(st, self.l, &t, &asked))
            {
                return Some(mk::var(st, x));
            }
        }
        if name == bytes::FROM {
            return bytes::from_evidence(self, st, params, depth);
        }
        let mut fields = vec![];
        if let (EQUIV | EXACT, [_, partial]) = (&*name, &params[..]) {
            let r = self.relation(st, *partial)?;
            for (_, member) in members(&name)?.0 {
                fields.push(self.law(st, r, member, depth)?.1);
            }
        } else if interface && name != PARTIAL {
            for field in self::fields(self.k, st, self.l, &name, &params)? {
                let field = instantiate_all(st, field, &fields);
                fields.push(self.evidence(st, field, depth.checked_sub(1)?)?);
            }
        }
        // a trait that asks for nothing is met by an implementation alone
        if fields.is_empty() {
            return None;
        }
        let ctor = konst(st, &format!("{name}.mk"));
        Some(mk::apps(st, ctor, params.into_iter().chain(fields)))
    }

    /// The relation of the `PartialEquiv` dictionary `partial`.
    fn relation(&self, st: &mut Store, partial: Tm) -> Option<Tm> {
        if let Some(r) = literal_field(st, partial, PARTIAL, 0) {
            return Some(r);
        }
        let partial = self.k.whnf(st, self.l, &partial)?;
        literal_field(st, partial, PARTIAL, 0)
    }
}

/// The parameters and the fields of the written dictionary `dict` of the
/// interface `name`.
fn literal(st: &Store, dict: Tm, name: &str) -> Option<(TmIds, TmIds)> {
    let count = members(name)?.1;
    let (f, _, args) = spine(st, dict)?;
    if f.strip_suffix(".mk") != Some(name) {
        return None;
    }
    let (params, fields) = args.split_at(args.len().checked_sub(count)?);
    Some((TmIds::from_slice(params), TmIds::from_slice(fields)))
}

/// The field `at` of the written dictionary `dict` of the interface `name`.
fn literal_field(st: &Store, dict: Tm, name: &str, at: usize) -> Option<Tm> {
    literal(st, dict, name)?.1.get(at).copied()
}

/// Each of the relations `known` applied as `R a b` in `t`, at all its
/// generic arguments, with `a`, each where it names none of `t`'s binders.
fn applied(st: &mut Store, known: &Relations, t: Tm, out: &mut Vec<(Tm, Tm)>) {
    let mut found: Vec<(Tm, u32)> = vec![];
    visit(st, t, &mut |u, depth| {
        if let Some(relation) = head_const(st, u)
            .filter(|name| name.ends_with("::equiv"))
            .and_then(|name| known.get(name))
            && arity(st, u) == relation.generics + 2
        {
            found.push((u, depth));
        }
        !matches!(
            st.tm_view(u),
            View::App { .. } | View::Pi { .. } | View::Lam { .. }
        )
    });
    for (u, depth) in found {
        if let Some((r, a, _)) = binary(st, u)
            && let (Some(r), Some(a)) = (unshift(st, r, depth), unshift(st, a, depth))
            && !out.iter().any(|(s, _)| *s == r)
        {
            out.push((r, a));
        }
    }
}

/// The type `t` of a binder with the binders before it, all of them,
/// replaced by `values`.
fn instantiate_all(st: &mut Store, t: Tm, values: &[Tm]) -> Tm {
    let each = values.iter().rev();
    each.fold(t, |t, v| instantiate(st, t, *v))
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
    !(matches!(name, PARTIAL | bytes::INTO) && at == 0)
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

/// `f a b` as `(f, a, b)`, `f` with its generic arguments.
fn binary(st: &mut Store, t: Tm) -> Option<(Tm, Tm, Tm)> {
    let (f, args) = mk::spine(st, t);
    let [generics @ .., a, b] = &args[..] else {
        return None;
    };
    Some((mk::apps(st, f, generics.iter().copied()), *a, *b))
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
    pub(super) fn concerns(&self, st: &mut Store, goal: Tm) -> bool {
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

/// Adds the laws of each relation of `known` that `items` declare to the
/// uses of a definition that names the relation, where the law does not
/// itself come to use that definition: it is admitted after them where it
/// can be, so that the search finds the laws (`logic.hole.laws`).
pub(super) fn order_after_laws<'a>(items: &mut [Item<'a>], known: &'a Relations) {
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        index.extend(item.names.iter().map(|&n| (n, i)));
    }
    let mut ours: Vec<(&str, Vec<(&str, usize)>)> = known
        .iter()
        .map(|(r, relation)| {
            let laws = relation.laws.iter();
            let laws = laws.filter_map(|(_, law)| Some((law.as_str(), *index.get(law.as_str())?)));
            (r.as_str(), laws.collect())
        })
        .filter(|(_, laws): &(_, Vec<_>)| !laws.is_empty())
        .collect();
    ours.sort_unstable();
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
        for (relation, laws) in &ours {
            if !items[i].uses.contains(relation) || laws.iter().any(|(_, j)| *j == i) {
                continue;
            }
            for &(law, j) in laws {
                if !items[i].uses.contains(law) && !reaches(items, j, i) {
                    items[i].uses.insert(law);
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
        View::App { f, args } => {
            let f = read_projections(st, f, memo);
            let args = st.args_items(args).into_iter();
            let args: TmIds = args.map(|a| read_projections(st, a, memo)).collect();
            mk::apps(st, f, args)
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
        c::LogicalTy::Snap { s } => Some(s.as_type(st)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::from_typed::search::prop;

    #[test]
    fn relation_applications_keep_context_order_and_forget_goals_and_closed_scopes() {
        let st = &mut c::new_store();
        let mut known = Relations::default();
        let [r, s, t] = ["R::equiv", "S::equiv", "T::equiv"].map(|name| {
            known.entry(name.to_string()).or_default();
            konst(st, name)
        });
        let x = mk::var(st, "x");
        let y = mk::var(st, "y");
        let rx = mk::apps(st, r, [x, y]);
        let ry = mk::apps(st, r, [y, x]);
        let sy = mk::apps(st, s, [y, x]);
        let tx = mk::apps(st, t, [x, x]);
        let mut apps = Applications::default();
        let mut l = vec![("p".into(), prop(rx)), ("q".into(), prop(sy))];
        assert_eq!(apps.collect(st, &known, &l, tx), [(r, x), (s, y), (t, x)]);
        assert_eq!(apps.collect(st, &known, &l, ry), [(r, x), (s, y)]);
        apps.truncate(1);
        l[1].1 = prop(tx);
        assert_eq!(apps.collect(st, &known, &l, ry), [(r, x), (t, x)]);
        apps.truncate(0);
        assert_eq!(apps.collect(st, &known, &[], ry), [(r, y)]);
    }
}
