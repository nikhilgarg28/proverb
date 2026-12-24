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

use super::deciders;
use super::search::{self, Computed};

/// The proposition `t`, as a logical type.
#[cfg(test)]
pub(super) fn prop(st: &mut proverb_store::terms::Store, t: &c::TmTree) -> c::LogicalTy {
    search::prop(c::tree::id(st, t))
}

/// A closed `goal` by computation ([`search::by_compute`]).
pub(super) fn by_compute(goal: &c::TmTree) -> Computed<c::TmTree> {
    let st = &mut c::new_store();
    let goal = c::tree::id(st, goal);
    match search::by_compute(st, goal) {
        Computed::Proof(proof) => Computed::Proof(c::tree::tree(st, proof)),
        Computed::No => Computed::No,
        Computed::Later => Computed::Later,
    }
}

/// The constant `name`, of no level.
pub(super) fn konst(name: &str) -> c::TmTree {
    c::tree::c(name, &[])
}

/// `true` or `false`.
pub(super) fn bool_const(b: bool) -> c::TmTree {
    konst(if b { "Bool.true" } else { "Bool.false" })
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

    /// The decider that computes a comparison of numbers, `goal`
    /// ([`deciders::of`]).
    pub fn of(goal: &'t c::TmTree) -> Option<Self> {
        let (head, levels, args) = spine(goal)?;
        let (name, args) = match (head, args.as_slice()) {
            ("Eq", &[ty, x, y]) if levels == [1] => match spine(ty)? {
                (ty, _, of) if of.is_empty() => (deciders::of_equality(ty)?, vec![x, y]),
                _ => return None,
            },
            (relation, &[x, y]) => (deciders::of_order(relation)?, vec![x, y]),
            _ => return None,
        };
        Some(Self { name, args })
    }

    /// The `bool` itself.
    pub fn term(&self) -> c::TmTree {
        apps(konst(self.name), self.args.iter().map(|a| (*a).clone()))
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

/// A proof of `body` at `t` from `p`, a proof of it at `v`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `v = t`, which is `h` turned
/// around by `Eq.rec`. `body` is the motive's body, under the binders of
/// the value (index 1) and of its equation.
pub(super) fn transport(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let eq = |a: c::TmTree, b: c::TmTree| c::tree::eq(ty.clone(), a, b);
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
            c::tree::c("Eq.rec", &[0, 1]),
            [ty.clone(), from, motive, minor, to, h],
        )
    };
    // `v = t`, from `h : t = v`.
    let back = rec(
        eq(t.clone(), c::TmTree::Bound { i: 0 }),
        eq(c::TmTree::Bound { i: 1 }, t.clone()),
        apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), t.clone()]),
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
    let motive = c::TmTree::Lam {
        domain: Box::new(ty.clone()),
        body: Box::new(c::TmTree::Lam {
            domain: Box::new(c::tree::eq(
                ty.clone(),
                t.clone(),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(body),
        }),
    };
    apps(
        c::tree::c("Eq.rec", &[0, 1]),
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
