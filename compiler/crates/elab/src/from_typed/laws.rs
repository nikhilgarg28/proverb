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
use proverb_store::terms::Store;

use super::holes::{instantiate, shift};
use super::search::{prop_of, spine};

const PARTIAL: &str = "std::logical::PartialEquiv.interface";
const EQUIV: &str = "std::logical::Equiv.interface";
const EXACT: &str = "std::logical::ExactEquiv.interface";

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
pub(super) type Entry = (String, c::TmTree, c::TmTree);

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
    let Some(ty) = prop_of(st, a) else {
        return vec![];
    };
    let dict = c::TmTree::Var { x: x.to_owned() };
    law_fields(k, st, &[], x, &ty, &dict)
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
    goal: &c::TmTree,
) -> Vec<(String, c::TmTree, c::TmTree)> {
    let mut atoms: Vec<(c::TmTree, c::TmTree)> = vec![];
    let mut props: Vec<c::TmTree> = l.iter().filter_map(|(_, a)| prop_of(st, a)).collect();
    props.push(goal.clone());
    for p in &props {
        relations(p, 0, &mut atoms);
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
    let witness = |st: &mut Store, x: c::Tm, interface: &str| {
        let w = k.logical_witness(st, x, trait_of(interface))?;
        let w = c::tree::tree(st, w);
        Some(named.iter().fold(w, |w, (x, y)| replace(&w, x, y)))
    };
    for (n, (r, a)) in atoms.iter().enumerate() {
        let id = c::tree::id(st, a);
        let Some((x, _)) = k.type_of(st, l, &id) else {
            continue;
        };
        let lowered = c::tree::tree(st, x);
        let Some(pe) = witness(st, x, PARTIAL) else {
            continue;
        };
        // the relation the witness defines, which must be the one written
        let Some(defined) = literal_field(&pe, PARTIAL, 0) else {
            continue;
        };
        let (did, rid) = (c::tree::id(st, &defined), c::tree::id(st, r));
        if !k.same(st, l, &did, &rid) {
            continue;
        }
        // the terms the witnesses spell as the program writes them: the
        // relation's arguments, its type as `a` is declared
        let mut written: Vec<(c::TmTree, c::TmTree)> = match (spine(&defined), spine(r)) {
            (Some((f, _, xs)), Some((g, _, ys))) if f == g && xs.len() == ys.len() => xs
                .into_iter()
                .zip(ys)
                .filter(|(x, y)| x != y)
                .map(|(x, y)| (x.clone(), y.clone()))
                .collect(),
            _ => vec![],
        };
        written.push((defined.clone(), r.clone()));
        let ty = match declared(st, l, a) {
            Some(t) => t,
            None => {
                let t = k.written_type(st, x, trait_of(PARTIAL));
                let t = c::tree::tree(st, t);
                named.iter().fold(t, |t, (x, y)| replace(&t, x, y))
            }
        };
        written.push((lowered, ty));
        // the largest first, a term the smaller ones are parts of
        written.sort_by_key(|(x, _)| std::cmp::Reverse(size(x)));
        for interface in [PARTIAL, EQUIV, EXACT] {
            let w = if interface == PARTIAL {
                Some(pe.clone())
            } else {
                witness(st, x, interface)
            };
            // a witness that names a definition not yet admitted, its own
            // member among them, gives no laws (`logic.hole.laws`)
            let Some(w) = w.filter(|w| {
                let id = c::tree::id(st, w);
                k.type_of(st, l, &id).is_some()
            }) else {
                continue;
            };
            let name = format!(
                "$c{n}.{}",
                interface.rsplit("::").next().unwrap_or(interface)
            );
            for (e, prop, proof) in literal_entries(k, st, l, &name, interface, &w) {
                let prop = written
                    .iter()
                    .fold(read_projections(&prop), |p, (x, y)| replace(&p, x, y));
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
) -> (Vec<c::TyParam>, Vec<(c::TmTree, c::TmTree)>) {
    let var = |x: String| c::TmTree::Var { x };
    let mut scope: Vec<c::TyParam> = vec![];
    let mut named = vec![];
    for (d, a) in l {
        let Some(ty) = prop_of(st, a) else {
            continue;
        };
        let Some((interface, _, args)) = spine(&ty) else {
            continue;
        };
        // the type, then the dictionaries of the relation's supertraits
        let (Some(_), Some(c::TmTree::Var { x })) = (members(interface), args.first()) else {
            continue;
        };
        let bound = trait_of(interface);
        let at = scope.iter().position(|q| q.name == *x).unwrap_or_else(|| {
            named.push((var(c::kernel::model_name(x)), var(x.clone())));
            scope.push(c::TyParam {
                name: x.clone(),
                bounds: vec![],
                maybe_linear: true,
                copy: false,
                phantom: false,
            });
            scope.len() - 1
        });
        if scope[at].bounds.iter().all(|b| b.r#trait != bound) {
            scope[at].bounds.push(c::Bound::new(bound));
            named.push((var(c::kernel::dict_name(x, bound)), var(d.clone())));
        }
    }
    (scope, named)
}

/// The field `at` of the written dictionary `dict` of the interface `name`.
fn literal_field(dict: &c::TmTree, name: &str, at: usize) -> Option<c::TmTree> {
    let (_, count) = members(name)?;
    let (f, _, xs) = spine(dict)?;
    if f != format!("{name}.mk") || xs.len() < count {
        return None;
    }
    xs.get(xs.len() - count + at).map(|x| (*x).clone())
}

/// The law entries of the written dictionary `dict` of the interface
/// `name`, at the parameters it is written with.
fn literal_entries(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &str,
    name: &str,
    dict: &c::TmTree,
) -> Vec<(String, c::TmTree, c::TmTree)> {
    let mut out = vec![];
    let Some((laws, count)) = members(name) else {
        return out;
    };
    let Some((f, _, xs)) = spine(dict) else {
        return out;
    };
    if f != format!("{name}.mk") || xs.len() < count {
        return out;
    }
    let params: Vec<c::TmTree> = xs[..xs.len() - count]
        .iter()
        .map(|p| (*p).clone())
        .collect();
    let Some(fields) = fields(k, st, l, name, &params) else {
        return out;
    };
    if fields.len() != count {
        return out;
    }
    for &(at, member) in laws {
        let proof = project(name, &params, &fields, at, dict);
        let prop = field_type(name, &params, &fields, at, dict);
        out.push((format!("{LAW}{member}.{x}"), prop, proof));
    }
    out
}

/// The number of nodes of `t`.
fn size(t: &c::TmTree) -> usize {
    match t {
        c::TmTree::App { f, a } => 1 + size(f) + size(a),
        c::TmTree::Pi { domain, body } | c::TmTree::Lam { domain, body } => {
            1 + size(domain) + size(body)
        }
        _ => 1,
    }
}

/// Each relation `R` applied as `R a b` in `t`, an implementation's
/// `equiv` (not a dictionary's field), with `a`, under `depth` binders,
/// each where it names none of them.
fn relations(t: &c::TmTree, depth: u32, out: &mut Vec<(c::TmTree, c::TmTree)>) {
    if let Some((r, a, _)) = binary(t)
        && spine(r).is_some_and(|(name, _, _)| name.ends_with("::equiv"))
        && let (Some(r), Some(a)) = (
            super::holes::unshift(r, depth),
            super::holes::unshift(a, depth),
        )
        && !out.iter().any(|(s, _)| *s == r)
    {
        out.push((r, a));
    }
    match t {
        c::TmTree::App { f, a } => {
            relations(f, depth, out);
            relations(a, depth, out);
        }
        c::TmTree::Pi { domain, body } | c::TmTree::Lam { domain, body } => {
            relations(domain, depth, out);
            relations(body, depth + 1, out);
        }
        _ => {}
    }
}

/// `t` with each `from` replaced by `to`.
fn replace(t: &c::TmTree, from: &c::TmTree, to: &c::TmTree) -> c::TmTree {
    if t == from {
        return to.clone();
    }
    let go = |u: &c::TmTree| Box::new(replace(u, from, to));
    match t {
        c::TmTree::App { f, a } => c::TmTree::App { f: go(f), a: go(a) },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: go(domain),
            body: Box::new(replace(body, &shift(from, 1), &shift(to, 1))),
        },
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: go(domain),
            body: Box::new(replace(body, &shift(from, 1), &shift(to, 1))),
        },
        _ => t.clone(),
    }
}

/// The law entries of `dict`, of type `ty`, when that is a relation
/// trait's interface.
fn law_fields(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &str,
    ty: &c::TmTree,
    dict: &c::TmTree,
) -> Vec<(String, c::TmTree, c::TmTree)> {
    let mut out = vec![];
    let Some((name, _, params)) = spine(ty) else {
        return out;
    };
    let Some((laws, count)) = members(name) else {
        return out;
    };
    let params: Vec<c::TmTree> = params.into_iter().cloned().collect();
    let Some(fields) = fields(k, st, l, name, &params) else {
        return out;
    };
    if fields.len() != count {
        return out;
    }
    for &(at, member) in laws {
        let proof = project(name, &params, &fields, at, dict);
        let prop = field_type(name, &params, &fields, at, dict);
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
    params: &[c::TmTree],
) -> Option<Vec<c::TmTree>> {
    let ctor = c::tree::id(st, &c::tree::c(&format!("{name}.mk"), &[]));
    let (ty, _) = k.type_of(st, l, &ctor)?;
    let mut ty = c::tree::tree(st, ty);
    for p in params {
        let c::TmTree::Pi { body, .. } = ty else {
            return None;
        };
        ty = instantiate(&body, p);
    }
    let mut out = vec![];
    while let c::TmTree::Pi { domain, body } = ty {
        out.push(*domain);
        ty = *body;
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
fn field_type(
    name: &str,
    params: &[c::TmTree],
    fields: &[c::TmTree],
    at: usize,
    dict: &c::TmTree,
) -> c::TmTree {
    // the field's type is under one binder per earlier field, the last
    // innermost
    let mut ty = fields[at].clone();
    for j in (0..at).rev() {
        ty = instantiate(&ty, &project(name, params, fields, j, dict));
    }
    ty
}

/// The field `at` of `dict` by the interface's recursor, whose one minor
/// premise returns that field (as [`super::logic::project_field`] builds
/// it over named fields).
fn project(
    name: &str,
    params: &[c::TmTree],
    fields: &[c::TmTree],
    at: usize,
    dict: &c::TmTree,
) -> c::TmTree {
    let n = fields.len();
    let mut minor = c::TmTree::Bound {
        i: (n - 1 - at) as u32,
    };
    for domain in fields.iter().rev() {
        minor = c::TmTree::Lam {
            domain: Box::new(domain.clone()),
            body: Box::new(minor),
        };
    }
    let whole = c::tree::apps(c::tree::c(name, &[]), params.iter().cloned());
    let under: Vec<c::TmTree> = params.iter().map(|p| shift(p, 1)).collect();
    let motive = c::TmTree::Lam {
        domain: Box::new(whole),
        body: Box::new(field_type(
            name,
            &under,
            fields,
            at,
            &c::TmTree::Bound { i: 0 },
        )),
    };
    let level = if proof_field(name, at) { 0 } else { 1 };
    c::tree::apps(
        c::tree::c(&format!("{name}.rec"), &[level]),
        params.iter().cloned().chain([motive, minor, dict.clone()]),
    )
}

/// The law entries in scope, by relation (`logic.hole.laws`).
#[derive(Default)]
pub(super) struct Laws {
    /// `exact: Π a b. R a b -> a = b`: the entry, `R` and the type.
    exact: Vec<(String, c::TmTree, c::TmTree)>,
    /// `refl: Π a. R a a`.
    refl: Vec<(String, c::TmTree, c::TmTree)>,
    /// `symm: Π a b. R a b -> R b a`.
    symm: Vec<(String, c::TmTree)>,
    /// `trans: Π a b c. R a b -> R b c -> R a c`.
    trans: Vec<(String, c::TmTree)>,
}

/// `f a b` as `(f, a, b)`.
fn binary(t: &c::TmTree) -> Option<(&c::TmTree, &c::TmTree, &c::TmTree)> {
    let c::TmTree::App { f, a: b } = t else {
        return None;
    };
    let c::TmTree::App { f, a } = &**f else {
        return None;
    };
    Some((f, a, b))
}

/// `Π x: X. body`, each domain and the innermost body.
fn pis(t: &c::TmTree) -> (Vec<&c::TmTree>, &c::TmTree) {
    let mut out = vec![];
    let mut t = t;
    while let c::TmTree::Pi { domain, body } = t {
        out.push(&**domain);
        t = body;
    }
    (out, t)
}

/// `R`, read from `R #i #j` under `under` binders: none of its own
/// variables bound there.
fn relation_at(t: &c::TmTree, i: u32, j: u32, under: u32) -> Option<c::TmTree> {
    let (r, a, b) = binary(t)?;
    if *a != (c::TmTree::Bound { i }) || *b != (c::TmTree::Bound { i: j }) {
        return None;
    }
    super::holes::unshift(r, under)
}

impl Laws {
    /// The law entries of `l`, each read from its proposition.
    pub(super) fn of(st: &Store, l: &[(String, c::LogicalTy)]) -> Laws {
        let mut out = Laws::default();
        for (x, a) in l {
            let Some(member) = x.strip_prefix(LAW).and_then(|r| r.split('.').next()) else {
                continue;
            };
            let Some(ty) = prop_of(st, a) else {
                continue;
            };
            let (domains, body) = pis(&ty);
            match (member, domains.as_slice()) {
                ("exact", [t, _, h]) => {
                    if let Some(r) = relation_at(h, 1, 0, 2)
                        && let Some(("Eq", _, args)) = spine(body)
                        && let [_, ..] = args.as_slice()
                    {
                        out.exact.push((x.clone(), r, (*t).clone()));
                    }
                }
                ("refl", [t]) => {
                    if let Some(r) = relation_at(body, 0, 0, 1) {
                        out.refl.push((x.clone(), r, (*t).clone()));
                    }
                }
                ("symm", [_, _, h]) => {
                    if let Some(r) = relation_at(h, 1, 0, 2) {
                        out.symm.push((x.clone(), r));
                    }
                }
                ("trans", [_, _, _, h, _]) => {
                    if let Some(r) = relation_at(h, 2, 1, 3) {
                        out.trans.push((x.clone(), r));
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
    pub(super) fn concerns(&self, goal: &c::TmTree) -> bool {
        let Some((r, _, _)) = binary(goal) else {
            return false;
        };
        self.refl.iter().any(|(_, s, _)| s == r)
            || self.symm.iter().any(|(_, s)| s == r)
            || self.trans.iter().any(|(_, s)| s == r)
    }

    /// The facts one known fact `(p, t)` gives by the laws: `a === b`
    /// from `a == b` and `!(a == b)` from `!(a === b)` by `exact`, and
    /// `!(a === b)` from `!(a == b)` by `refl`.
    pub(super) fn facts_of(
        &self,
        p: &c::TmTree,
        t: &c::TmTree,
        out: &mut Vec<(c::TmTree, c::TmTree)>,
    ) {
        let var = |x: &str| c::TmTree::Var { x: x.to_string() };
        if let Some((r, a, b)) = binary(t) {
            for (e, er, ty) in &self.exact {
                if er == r {
                    out.push((
                        c::tree::apps(var(e), [a.clone(), b.clone(), p.clone()]),
                        c::tree::eq(ty.clone(), a.clone(), b.clone()),
                    ));
                }
            }
        }
        let Some(negated) = not(t) else {
            return;
        };
        // `!(a === b)`, a proof `p`: `fun r: R a b => p (exact a b r)`
        if let Some(("Eq", _, args)) = spine(negated)
            && let &[ty, a, b] = args.as_slice()
        {
            for (e, r, ety) in &self.exact {
                if ety == ty {
                    let rab = c::tree::apps(r.clone(), [a.clone(), b.clone()]);
                    let proof = c::TmTree::Lam {
                        domain: Box::new(rab.clone()),
                        body: Box::new(c::tree::app(
                            shift(p, 1),
                            c::tree::apps(
                                var(e),
                                [shift(a, 1), shift(b, 1), c::TmTree::Bound { i: 0 }],
                            ),
                        )),
                    };
                    out.push((proof, not_prop(rab)));
                }
            }
        }
        // `!(a == b)`: `fun q: a = b => p (cast (refl a) along q)`
        if let Some((r, a, b)) = binary(negated) {
            for (e, er, ty) in &self.refl {
                if er == r {
                    let eq = c::tree::eq(ty.clone(), a.clone(), b.clone());
                    let along = transport(
                        ty,
                        r,
                        a,
                        b,
                        &c::tree::app(var(e), a.clone()),
                        &c::TmTree::Bound { i: 0 },
                        1,
                    );
                    let proof = c::TmTree::Lam {
                        domain: Box::new(eq.clone()),
                        body: Box::new(c::tree::app(shift(p, 1), along)),
                    };
                    out.push((proof, not_prop(eq)));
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
        goal: &c::TmTree,
        known: &[(c::TmTree, c::TmTree)],
        equal: &mut dyn FnMut(&c::TmTree) -> Option<c::TmTree>,
    ) -> Option<c::TmTree> {
        let (r, x, y) = binary(goal)?;
        let var = |x: &str| c::TmTree::Var { x: x.to_string() };
        let fact = |a: &c::TmTree, b: &c::TmTree| {
            let want = c::tree::apps(r.clone(), [a.clone(), b.clone()]);
            known
                .iter()
                .find(|(_, t)| *t == want)
                .map(|(p, _)| p.clone())
        };
        let symm = self.symm.iter().find(|(_, s)| s == r).map(|(e, _)| e);
        // `R a b` from a fact in either direction
        let either = |a: &c::TmTree, b: &c::TmTree| -> Option<c::TmTree> {
            fact(a, b).or_else(|| {
                let back = fact(b, a)?;
                Some(c::tree::apps(var(symm?), [b.clone(), a.clone(), back]))
            })
        };
        if let Some(e) = symm
            && let Some(p) = fact(y, x)
        {
            return Some(c::tree::apps(var(e), [y.clone(), x.clone(), p]));
        }
        if let Some((e, _)) = self.trans.iter().find(|(_, s)| s == r) {
            // a middle term: one end of a fact about `x`
            for (_, t) in known {
                let Some((tr, a, b)) = binary(t) else {
                    continue;
                };
                if tr != r {
                    continue;
                }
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
                if let (Some(h1), Some(h2)) = (either(x, m), either(m, y)) {
                    return Some(c::tree::apps(
                        var(e),
                        [x.clone(), m.clone(), y.clone(), h1, h2],
                    ));
                }
            }
        }
        for (e, er, ty) in &self.refl {
            if er != r {
                continue;
            }
            if let Some(q) = equal(&c::tree::eq(ty.clone(), x.clone(), y.clone())) {
                return Some(transport(
                    ty,
                    r,
                    x,
                    y,
                    &c::tree::app(var(e), x.clone()),
                    &q,
                    0,
                ));
            }
        }
        None
    }
}

/// `!p` as `p`.
fn not(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Pi { domain, body } if matches!(&**body, c::TmTree::Const { name, .. } if name == "False") => {
            Some(domain)
        }
        _ => None,
    }
}

fn not_prop(p: c::TmTree) -> c::TmTree {
    c::TmTree::Pi {
        domain: Box::new(p),
        body: Box::new(c::tree::c("False", &[])),
    }
}

/// `R a b` from `w: R a a` along `q: a = b`, standing `by` binders below
/// where `ty`, `r`, `a`, `b` and `w` are written:
/// `Eq.rec ty a (fun z _ => R a z) w b q`.
fn transport(
    ty: &c::TmTree,
    r: &c::TmTree,
    a: &c::TmTree,
    b: &c::TmTree,
    w: &c::TmTree,
    q: &c::TmTree,
    by: u32,
) -> c::TmTree {
    let s = |t: &c::TmTree, n: u32| shift(t, by + n);
    let motive = c::TmTree::Lam {
        domain: Box::new(s(ty, 0)),
        body: Box::new(c::TmTree::Lam {
            domain: Box::new(c::tree::eq(s(ty, 1), s(a, 1), c::TmTree::Bound { i: 0 })),
            body: Box::new(c::tree::apps(s(r, 2), [s(a, 2), c::TmTree::Bound { i: 1 }])),
        }),
    };
    c::tree::apps(
        c::tree::c("Eq.rec", &[0, 1]),
        [s(ty, 0), s(a, 0), motive, s(w, 0), s(b, 0), q.clone()],
    )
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
                (
                    q.name.clone(),
                    c::Ty::Param {
                        name: format!("${i}"),
                    },
                )
            })
            .collect();
        let key = format!("{:?}", m.ty.subst_types(&sigma));
        let witness = c::tree::tree(st, m.witness);
        let members: Vec<String> = super::holes::constants(&witness)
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

/// `uses`, each entry a definition's name and the names it uses, with the
/// members of each law group added to the uses of a definition that names
/// the group's relation, outside the group, where the member does not
/// itself come to use that definition.
pub(super) fn order_after_laws(
    uses: &mut [(String, std::collections::BTreeSet<String>)],
    groups: &[(Vec<String>, Vec<String>)],
) {
    use std::collections::{BTreeMap, BTreeSet};
    if groups.is_empty() {
        return;
    }
    let index: BTreeMap<String, usize> = uses
        .iter()
        .enumerate()
        .map(|(i, (n, _))| (n.clone(), i))
        .collect();
    // whether `from` comes to use `to`
    let reaches = |uses: &[(String, BTreeSet<String>)], from: usize, to: &str| {
        let mut seen = BTreeSet::new();
        let mut stack = vec![from];
        while let Some(i) = stack.pop() {
            if !seen.insert(i) {
                continue;
            }
            for u in &uses[i].1 {
                if u == to {
                    return true;
                }
                if let Some(&j) = index.get(u) {
                    stack.push(j);
                }
            }
        }
        false
    };
    for i in 0..uses.len() {
        for (members, relations) in groups {
            let name = uses[i].0.clone();
            if members.contains(&name) || !relations.iter().any(|r| uses[i].1.contains(r)) {
                continue;
            }
            for m in members {
                let Some(&j) = index.get(m) else { continue };
                if !uses[i].1.contains(m) && !reaches(uses, j, &name) {
                    uses[i].1.insert(m.clone());
                }
            }
        }
    }
}

/// `t` with each projection of a written dictionary of a relation trait,
/// `I.rec P motive minor (I.mk P fields) args`, read as the field it
/// projects, `minor fields args` reduced: the laws of a concrete type then
/// state its relation as the search sees it written.
fn read_projections(t: &c::TmTree) -> c::TmTree {
    let t = match t {
        c::TmTree::App { f, a } => c::TmTree::App {
            f: Box::new(read_projections(f)),
            a: Box::new(read_projections(a)),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: Box::new(read_projections(domain)),
            body: Box::new(read_projections(body)),
        },
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: Box::new(read_projections(domain)),
            body: Box::new(read_projections(body)),
        },
        t => t.clone(),
    };
    let Some((name, _, args)) = spine(&t) else {
        return t;
    };
    let Some(interface) = name.strip_suffix(".rec") else {
        return t;
    };
    let Some((_, count)) = members(interface) else {
        return t;
    };
    // the interface's parameters: those its constructor takes before its fields
    let Some(major) = args.iter().position(|a| {
        spine(a).is_some_and(|(n, _, xs)| n == format!("{interface}.mk") && xs.len() >= count)
    }) else {
        return t;
    };
    if major < 2 {
        return t;
    }
    let minor = args[major - 1];
    let (_, _, xs) = spine(args[major]).unwrap();
    let fields = &xs[xs.len() - count..];
    let mut body = minor.clone();
    for f in fields {
        let c::TmTree::Lam { body: b, .. } = body else {
            return t;
        };
        body = super::holes::instantiate(&b, f);
    }
    let mut out = body;
    for a in &args[major + 1..] {
        out = beta(out, (*a).clone());
    }
    out
}

fn beta(f: c::TmTree, a: c::TmTree) -> c::TmTree {
    match f {
        c::TmTree::Lam { body, .. } => super::holes::instantiate(&body, &a),
        f => c::TmTree::App {
            f: Box::new(f),
            a: Box::new(a),
        },
    }
}

/// The type `l` declares `a` at, when `a` is a variable of it.
fn declared(st: &mut Store, l: &[(String, c::LogicalTy)], a: &c::TmTree) -> Option<c::TmTree> {
    let c::TmTree::Var { x } = a else {
        return None;
    };
    match &l.iter().rev().find(|(y, _)| y == x)?.1 {
        c::LogicalTy::Ty { r#type } => Some(c::tree::tree(st, *r#type)),
        c::LogicalTy::Snap { s } => {
            let t = c::Shape::as_type(st, Some(*s));
            Some(c::tree::tree(st, t))
        }
        _ => None,
    }
}
