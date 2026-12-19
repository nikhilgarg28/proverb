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

/// A law entry for each law field of each relation dictionary in `l`:
/// its name, proposition and proof, the field projected from the
/// dictionary.
pub(super) fn entries(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(String, c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (x, a) in l {
        if x.starts_with(LAW) {
            continue;
        }
        let Some(ty) = prop_of(st, a) else {
            continue;
        };
        let Some((name, _, params)) = spine(&ty) else {
            continue;
        };
        let Some((laws, count)) = members(name) else {
            continue;
        };
        let params: Vec<c::TmTree> = params.into_iter().cloned().collect();
        let Some(fields) = fields(k, st, l, name, &params) else {
            continue;
        };
        if fields.len() != count {
            continue;
        }
        let dict = c::TmTree::Var { x: x.clone() };
        for &(at, member) in laws {
            let proof = project(name, &params, &fields, at, &dict);
            let prop = field_type(name, &params, &fields, at, &dict);
            out.push((format!("{LAW}{member}.{x}"), prop, proof));
        }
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
        self.exact.is_empty() && self.refl.is_empty() && self.symm.is_empty() && self.trans.is_empty()
    }

    /// The facts one known fact `(p, t)` gives by the laws: `a === b`
    /// from `a == b` and `!(a == b)` from `!(a === b)` by `exact`, and
    /// `!(a === b)` from `!(a == b)` by `refl`.
    pub(super) fn facts_of(&self, p: &c::TmTree, t: &c::TmTree, out: &mut Vec<(c::TmTree, c::TmTree)>) {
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
            known.iter().find(|(_, t)| *t == want).map(|(p, _)| p.clone())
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
                    return Some(c::tree::apps(var(e), [x.clone(), m.clone(), y.clone(), h1, h2]));
                }
            }
        }
        for (e, er, ty) in &self.refl {
            if er != r {
                continue;
            }
            if let Some(q) = equal(&c::tree::eq(ty.clone(), x.clone(), y.clone())) {
                return Some(transport(ty, r, x, y, &c::tree::app(var(e), x.clone()), &q, 0));
            }
        }
        None
    }
}

/// `!p` as `p`.
fn not(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Pi { domain, body }
            if matches!(&**body, c::TmTree::Const { name, .. } if name == "False") =>
        {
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
