//! Proof terms written out as trees, for elaboration's code that builds
//! them so: the proof search itself works on the store's terms ([`term`]).
//!
//! A tree can be exponentially larger than the term the store holds, so
//! what is read from the store is written out only where it is known to
//! be small.
//!
//! [`term`]: super::term

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::apps;
use proverb_store::terms::Store;

use super::search;

/// The proposition `t`, as a logical type.
pub(super) fn prop(st: &mut Store, t: &c::TmTree) -> c::LogicalTy {
    search::prop(c::tree::id(st, t))
}

/// The proposition of `a`, where `a` is one ([`search::prop_of`]).
pub(super) fn prop_of(st: &Store, a: &c::LogicalTy) -> Option<c::TmTree> {
    search::prop_of(a).map(|t| c::tree::tree(st, t))
}

/// A closed `goal` by computation ([`search::by_compute`]).
pub(super) fn by_compute(goal: &c::TmTree) -> Option<c::TmTree> {
    let st = &mut c::new_store();
    let goal = c::tree::id(st, goal);
    let proof = search::by_compute(st, goal)?;
    Some(c::tree::tree(st, proof))
}

/// `(fun x => b) a ..` with its head redexes reduced.
pub(super) fn beta_head(t: c::TmTree) -> c::TmTree {
    let mut t = t;
    loop {
        let c::TmTree::App { f, a } = &t else {
            return t;
        };
        let f = beta_head((**f).clone());
        match f {
            c::TmTree::Lam { body, .. } => t = super::holes::instantiate(&body, a),
            f => {
                return c::TmTree::App {
                    f: Box::new(f),
                    a: a.clone(),
                };
            }
        }
    }
}

/// `t` occurs in `u`.
pub(super) fn occurs(t: &c::TmTree, u: &c::TmTree) -> bool {
    let mut found = false;
    super::binding::visit(u, 0, &mut |node, depth| {
        if node != t {
            return false;
        }
        found |= *node != c::TmTree::Bound { i: depth };
        true
    })
    .is_some()
        && found
}

pub(super) fn transport_at(
    level: u32,
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let eq = |a: c::TmTree, b: c::TmTree| apps(c::tree::c("Eq", &[level]), [ty.clone(), a, b]);
    let rec = |motive_eq: c::TmTree,
               motive_body: c::TmTree,
               minor: c::TmTree,
               from: c::TmTree,
               to: c::TmTree,
               h: c::TmTree| {
        let motive = c::TmTree::Lam {
            domain: Box::new(ty.clone()),
            body: Box::new(c::TmTree::Lam {
                domain: Box::new(motive_eq),
                body: Box::new(motive_body),
            }),
        };
        apps(
            c::tree::c("Eq.rec", &[0, level]),
            [ty.clone(), from, motive, minor, to, h],
        )
    };
    // `v = t`, from `h : t = v`.
    let back = rec(
        eq(t.clone(), c::TmTree::Bound { i: 0 }),
        eq(c::TmTree::Bound { i: 1 }, t.clone()),
        apps(c::tree::c("Eq.refl", &[level]), [ty.clone(), t.clone()]),
        t.clone(),
        v.clone(),
        h.clone(),
    );
    rec(
        eq(v.clone(), c::TmTree::Bound { i: 0 }),
        body,
        p,
        v.clone(),
        t.clone(),
        back,
    )
}

/// A proof of `body` at `v` from `p`, a proof of it at `t`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `h`.
pub(super) fn forward(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    forward_at(1, ty, t, v, h, body, p)
}

pub(super) fn forward_at(
    level: u32,
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let motive = c::TmTree::Lam {
        domain: Box::new(ty.clone()),
        body: Box::new(c::TmTree::Lam {
            domain: Box::new(apps(
                c::tree::c("Eq", &[level]),
                [ty.clone(), t.clone(), c::TmTree::Bound { i: 0 }],
            )),
            body: Box::new(body),
        }),
    };
    apps(
        c::tree::c("Eq.rec", &[0, level]),
        [ty.clone(), t.clone(), motive, p, v.clone(), h.clone()],
    )
}

/// `t` with the variable `x` replaced by the binder index `depth` (counted
/// from where `t` stands), shifting under `t`'s own binders; `None` where
/// `t` has a form this walk does not look into.
pub(super) fn abstract_var(t: &c::TmTree, x: &str, depth: u32) -> Option<c::TmTree> {
    abstract_term(t, &c::TmTree::Var { x: x.to_string() }, depth)
}

/// `t` with each occurrence of `target`, a term with no loose binder,
/// replaced by the binder `depth`.
pub(super) fn abstract_term(t: &c::TmTree, target: &c::TmTree, depth: u32) -> Option<c::TmTree> {
    super::binding::bind(t.clone(), &|u| (u == target).then_some(depth))
}

/// The head constant of `t` and its arguments.
pub(super) fn spine(t: &c::TmTree) -> Option<(&str, &[u32], Vec<&c::TmTree>)> {
    let mut args = Vec::new();
    let mut f = t;
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::TmTree::Const { name, levels } => Some((name, levels, args)),
        _ => None,
    }
}

/// Whether `t`, under `d` of its own binders, names a binder outside it.
/// Reads the term in place and stops at the first one.
pub(super) fn has_loose(t: &c::TmTree, d: u32) -> bool {
    use c::TmTree as T;
    let here = |t: &T| has_loose(t, d);
    match t {
        T::Bound { i } => *i >= d,
        T::ShapeTy { s } => shape_has_loose(s, d),
        T::App { f, a } => here(f) || here(a),
        T::Lam { domain, body } | T::Pi { domain, body } => here(domain) || has_loose(body, d + 1),
        T::LetE { ty, value, body } => here(ty) || here(value) || has_loose(body, d + 1),
        T::Field { t, .. } | T::IsBool { t, .. } => here(t),
        T::SetField { t, v, .. } => here(t) || here(v),
        T::Record { s, values } | T::Variant { s, values, .. } => {
            shape_has_loose(s, d) || values.iter().any(here)
        }
        T::Cases { s, t, r, arms, .. } => {
            shape_has_loose(s, d) || here(t) || here(r) || arms.iter().any(here)
        }
        T::Model { t, r } => here(t) || here(r),
        T::Var { .. }
        | T::Const { .. }
        | T::Nat { .. }
        | T::Sort { .. }
        | T::Unrepresented { .. }
        | T::Hole { .. }
        | T::Now { .. } => false,
    }
}

/// [`has_loose`] of the types in a shape, at the depths [`map_shape`]
/// gives them.
fn shape_has_loose(s: &c::ShapeTree, d: u32) -> bool {
    match s {
        c::ShapeTree::Scalar { r#type: t } | c::ShapeTree::Proof { prop: t } => has_loose(t, d),
        c::ShapeTree::Record { fields, .. } => fields
            .iter()
            .zip(d..)
            .any(|((_, s), d)| shape_has_loose(s, d)),
        c::ShapeTree::Enum { variants, .. } => variants.iter().any(|(_, s)| shape_has_loose(s, d)),
    }
}

/// [`transport_at`] a type of the first universe.
pub(super) fn transport(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    transport_at(1, ty, t, v, h, body, p)
}
