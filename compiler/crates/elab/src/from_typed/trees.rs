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
use std::sync::Arc;

/// The proposition `t`, as a logical type.
pub(super) fn prop(st: &mut Store, t: &c::TmTree) -> c::LogicalTy {
    super::search::prop(c::tree::id(st, t))
}

/// The proposition of `a`, where `a` is one (`search::prop_of`).
pub(super) fn prop_of(st: &Store, a: &c::LogicalTy) -> Option<c::TmTree> {
    super::search::prop_of(a).map(|t| c::tree::tree(st, t))
}

/// The constant `name`, of no level.
pub(super) fn konst(name: &str) -> c::TmTree {
    c::tree::c(name, &[])
}

/// `true` or `false`.
pub(super) fn bool_const(b: bool) -> c::TmTree {
    konst(if b { "Bool.true" } else { "Bool.false" })
}

/// Whether `t` has a proof still to be found (`elab.hole`).
pub(super) fn has_hole(t: &c::TmTree) -> bool {
    t.holes().iter().any(|(_, now)| now.is_none())
}

/// A decider at its arguments ([`super::deciders`]).
pub(super) struct Decider<'t> {
    name: &'t str,
    args: Vec<&'t c::TmTree>,
}

impl<'t> Decider<'t> {
    /// The call `d` of a decider.
    pub fn call(d: &'t c::TmTree) -> Option<Self> {
        let (name, _, args) = spine(d)?;
        Some(Self { name, args })
    }

    /// The proposition it decides, from `h : d === true`.
    pub fn sound(&self, h: c::TmTree) -> c::TmTree {
        self.lemma("sound", h)
    }

    /// The negation of that proposition, from `h : d === false`.
    pub fn refute(&self, h: c::TmTree) -> c::TmTree {
        self.lemma("refute", h)
    }

    fn lemma(&self, which: &str, premise: c::TmTree) -> c::TmTree {
        let args = self.args.iter().map(|a| (*a).clone());
        let lemma = konst(&format!("{}.{which}", self.name));
        apps(lemma, args.chain([premise]))
    }
}

/// `(fun x => b) a ..` with its head redexes reduced.
pub(super) fn beta_head(t: c::TmTree) -> c::TmTree {
    let (mut head, mut args) = unapplied(t);
    while matches!(head, c::TmTree::Lam { .. }) && !args.is_empty() {
        (head, args) = unapplied(applied(&head, args));
    }
    apps(head, args)
}

/// `f a ..` with each leading binder of `f` that has an argument here
/// replaced by it, in one pass.
pub(super) fn applied(f: &c::TmTree, mut args: Vec<c::TmTree>) -> c::TmTree {
    let mut body = f;
    let mut taken = 0;
    while let c::TmTree::Lam { body: b, .. } = body
        && taken < args.len()
    {
        body = b;
        taken += 1;
    }
    let rest = args.split_off(taken);
    let args: Vec<&c::TmTree> = args.iter().collect();
    apps(super::holes::instantiate_all(body, &args), rest)
}

/// `f a ..` taken apart: `f`, no application itself, and its arguments.
pub(super) fn unapplied(mut t: c::TmTree) -> (c::TmTree, Vec<c::TmTree>) {
    let mut args = vec![];
    while let c::TmTree::App { f, a } = t {
        args.push(Arc::unwrap_or_clone(a));
        t = Arc::unwrap_or_clone(f);
    }
    args.reverse();
    (t, args)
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
        domain: Arc::new(ty.clone()),
        body: Arc::new(c::TmTree::Lam {
            domain: Arc::new(apps(
                c::tree::c("Eq", &[level]),
                [ty.clone(), t.clone(), c::TmTree::Bound { i: 0 }],
            )),
            body: Arc::new(body),
        }),
    };
    apps(
        c::tree::c("Eq.rec", &[0, level]),
        [ty.clone(), t.clone(), motive, p, v.clone(), h.clone()],
    )
}

/// The list type and the range of the snapshot type of an array or a slice,
/// a list with a proof about its length (`types.logical.snapshot`).
pub(super) fn bounded_list(t: &c::TmTree) -> Option<(&c::TmTree, &c::TmTree)> {
    let c::TmTree::App { f, a: range } = t else {
        return None;
    };
    match &**f {
        c::TmTree::App { f, a: list } if matches!(&**f, c::TmTree::Const { name, .. } if &**name == "PSigma") => {
            Some((list, range))
        }
        _ => None,
    }
}

/// The list of the snapshot `x` of an array or a slice.
pub(super) fn list_of(list: &c::TmTree, range: &c::TmTree, x: c::TmTree) -> c::TmTree {
    apps(
        c::tree::c("PSigma.fst", &[1, 0]),
        [list.clone(), range.clone(), x],
    )
}

/// Two arrays or two slices of the snapshot type `ty` with equal lists are
/// the same, `fun a b (h: fst a = fst b) => _ : a = b`:
/// `Eq.rec (fun v _ => forall q: range v, a = mk v q) (fun q => refl a) h (snd b)`,
/// which is `a = b` by pair eta, and `q` is `snd a` by proof irrelevance.
/// `ty` is closed under the binders added here.
pub(super) fn same_lists(ty: &c::TmTree) -> Option<c::TmTree> {
    use c::tree::{app, bound, c, eq, lam, pi};
    let (list, range) = bounded_list(ty)?;
    let first = |i| list_of(list, range, bound(i));
    let made = |v, q| {
        apps(
            c("PSigma.mk", &[1, 0]),
            [list.clone(), range.clone(), bound(v), bound(q)],
        )
    };
    // under a, b, h, v and its equation, then q
    let motive = lam(
        list.clone(),
        lam(
            eq(list.clone(), first(3), bound(0)),
            pi(
                app(range.clone(), bound(1)),
                eq(ty.clone(), bound(5), made(2, 0)),
            ),
        ),
    );
    let base = lam(
        app(range.clone(), first(2)),
        apps(c("Eq.refl", &[1]), [ty.clone(), bound(3)]),
    );
    let along = apps(
        c("Eq.rec", &[0, 1]),
        [list.clone(), first(2), motive, base, first(1), bound(0)],
    );
    let proof = apps(
        c("PSigma.snd", &[1, 0]),
        [list.clone(), range.clone(), bound(1)],
    );
    Some(lam(
        ty.clone(),
        lam(
            ty.clone(),
            lam(eq(list.clone(), first(1), first(0)), app(along, proof)),
        ),
    ))
}

/// `t` with the variable `x` replaced by the binder index `depth` (counted
/// from where `t` stands), shifting under `t`'s own binders; `None` where
/// `t` has a form this walk does not look into.
pub(super) fn abstract_var(t: &c::TmTree, x: &str, depth: u32) -> Option<c::TmTree> {
    super::binding::bind(t.clone(), &|u| match u {
        c::TmTree::Var { x: name } if name == x => Some(depth),
        _ => None,
    })
}

/// `t` with each occurrence of `target`, a term with no loose binder,
/// replaced by the binder `depth`.
pub(super) fn abstract_term(t: &c::TmTree, target: &c::TmTree, depth: u32) -> Option<c::TmTree> {
    super::binding::bind(t.clone(), &|u| (u == target).then_some(depth))
}

/// The head constant of `t` and its arguments.
pub(super) fn spine(
    t: &c::TmTree,
) -> Option<(&str, &[proverb_core::proof_kernel::Level], Vec<&c::TmTree>)> {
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
