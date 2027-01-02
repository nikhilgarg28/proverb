//! Types of one extent (`partial.slot.layout`, RFC 0216): a slot and its payload, and
//! records, unions and arrays of such parts.
//!
//! Their layouts are not one term, since only the payload gives spare values. The prelude proves of each way a layout is built that parts of
//! one extent give a layout of one extent (`Layout.Same`). [`plain`] applies
//! those lemmas along a term, down to the layout without the wrappers: two
//! types have one extent if that is one term for both. It runs only on a
//! layout that a goal or a fact measures and that is not known.

use super::search::{has_type, prop};
use super::term::{Tm, args_of, is_nat, spine, tm};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::mk;
use proverb_store::terms::Store;

/// `f(t) === f(u)`, for the plain layout `u` of `t` and `f` its size or, not
/// for `size`, its alignment: `f(u)` with the proof, and none where `t` is
/// plain.
pub(super) fn measured(st: &mut Store, size: bool, m: Tm, t: Tm) -> Option<(Tm, Tm)> {
    let (u, same) = plain(st, m, t)?;
    let read = Read::of(st, m, t, u, same);
    Some(match size {
        true => {
            let proof = tm!(st, ["And.left"(read.sizes)(read.rest)(read.proof)]);
            (tm!(st, ["Layout.size" m u]), proof)
        }
        false => {
            let rest = tm!(st, ["And.right"(read.sizes)(read.rest)(read.proof)]);
            let proof = tm!(st, ["And.left" (read.aligns) (read.fits) rest]);
            (tm!(st, ["Layout.align" m u]), proof)
        }
    })
}

/// A proof of `goal`, that a type fits, from `known`, proved by `h`, that
/// one of its extent does.
pub(super) fn fits(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: Tm,
    h: Tm,
) -> Option<Tm> {
    let (_, _, xs) = spine(st, known)?;
    let (_, _, ys) = spine(st, goal)?;
    let (&a, &b) = (xs.last()?, ys.last()?);
    let m = limit(st, a).or_else(|| limit(st, b))?;
    let (left, right) = (plain(st, m, a), plain(st, m, b));
    let u = left.map_or(a, |(u, _)| u);
    if right.map_or(b, |(u, _)| u) != u {
        return None;
    }
    // from `a` to `u`, then back to `b`
    let mut proof = h;
    if let Some((_, same)) = left {
        let carry = Read::of(st, m, a, u, same).carry(st, "And.left");
        proof = mk::app(st, carry, proof);
    }
    if let Some((_, same)) = right {
        let carry = Read::of(st, m, b, u, same).carry(st, "And.right");
        proof = mk::app(st, carry, proof);
    }
    has_type(k, st, l, proof, &prop(goal)).then_some(proof)
}

/// What `Layout.same_read` says of two layouts, and its proof.
struct Read {
    sizes: Tm,
    aligns: Tm,
    /// The second fits where the first does, and the other way.
    there: Tm,
    back: Tm,
    fits: Tm,
    /// `aligns && fits`
    rest: Tm,
    proof: Tm,
}

impl Read {
    /// For `same`, a proof of `Layout.Same m a b`.
    fn of(st: &mut Store, m: Tm, a: Tm, b: Tm, same: Tm) -> Read {
        let proof = tm!(st, ["Layout.same_read" m a b same]);
        let sizes = tm!(st, ["Eq" @[1] ["Nat"] ["Layout.size" m a] ["Layout.size" m b]]);
        let aligns = tm!(st, ["Eq" @[1] ["Nat"] ["Layout.align" m a] ["Layout.align" m b]]);
        let there = tm!(st, [pi ["Layout.in_range" m a] ["Layout.in_range" m b]]);
        let back = tm!(st, [pi ["Layout.in_range" m b] ["Layout.in_range" m a]]);
        let fits = tm!(st, ["And" there back]);
        let rest = tm!(st, ["And" aligns fits]);
        Read {
            sizes,
            aligns,
            there,
            back,
            fits,
            rest,
            proof,
        }
    }

    /// The implication on `side` of `there && back`.
    fn carry(self, st: &mut Store, side: &str) -> Tm {
        let (there, back) = (self.there, self.back);
        let rest = tm!(st, ["And.right"(self.sizes)(self.rest)(self.proof)]);
        let fits = tm!(st, ["And.right" (self.aligns) (self.fits) rest]);
        let side = mk::c(st, side, &[]);
        tm!(st, [side there back fits])
    }
}

/// The limit that the layout `t` is built at, where it is built of parts
/// that are not all known.
fn limit(st: &Store, t: Tm) -> Option<Tm> {
    match spine(st, t)? {
        ("Layout.whole" | "Layout.array" | "Layout.repeated", _, args) => args.first().copied(),
        _ => None,
    }
}

/// For extent proofs only. A repeated field has the extent of an array.
/// The choice of spare value can differ, even for two identical fields.
pub(super) fn array(st: &Store, t: Tm) -> Option<[Tm; 3]> {
    args_of(st, t, "Layout.array").or_else(|| {
        let [m, _, elem, n] = args_of(st, t, "Layout.repeated")?;
        Some([m, elem, n])
    })
}

/// A fixed row chooses between two spare values. Its offsets and extent
/// always come from the first row. This does not hold for `Layout.ordered`.
pub(super) fn fixed_row(st: &Store, parts: Tm) -> Tm {
    args_of(st, parts, "Layout.better").map_or(parts, |[_, first, _]| first)
}

/// The layout `t` with each struct of one field, and each union of one
/// payload, as that part, and a proof that it has the extent of `t`: none
/// where there is no such part.
fn plain(st: &mut Store, m: Tm, t: Tm) -> Option<(Tm, Tm)> {
    if let Some([_, elem, n]) = array(st, t) {
        let Some((u, same)) = plain(st, m, elem) else {
            let to = tm!(st, ["Layout.array" m elem n]);
            return (to != t).then(|| (to, tm!(st, ["Layout.same_refl" m to])));
        };
        let to = tm!(st, ["Layout.array" m u n]);
        return Some((to, tm!(st, ["Layout.array_same" m elem u n same])));
    }
    let [_, p] = args_of(st, t, "Layout.whole")?;
    if let Some((part, same)) = only_part(st, m, t, p) {
        return Some(match plain(st, m, part) {
            None => (part, same),
            Some((u, rest)) => (u, tm!(st, ["Layout.same_trans" m t part u same rest])),
        });
    }
    let row = fixed_row(st, p);
    let Some((q, same)) = plain_parts(st, m, row) else {
        if row == p {
            return None;
        }
        let to = tm!(st, ["Layout.whole" m row]);
        return Some((to, tm!(st, ["Layout.same_refl" m to])));
    };
    let to = tm!(st, ["Layout.whole" m q]);
    Some((to, tm!(st, ["Layout.whole_same" m row q same])))
}

/// The one field or payload of `t`, which places the parts `p`, with a proof
/// that `t` has its extent.
fn only_part(st: &mut Store, m: Tm, t: Tm, p: Tm) -> Option<(Tm, Tm)> {
    let (lemma, [_, start, part]) = match args_of(st, p, "Layout.field") {
        Some(args) => ("Layout.alone", args),
        None => ("Layout.only", args_of(st, p, "Layout.variant")?),
    };
    if !nothing(st, start) {
        return None;
    }
    let lemma = mk::c(st, lemma, &[]);
    let proof = tm!(st, [lemma m part]);
    // the kernel computes a start that is not written as none
    let same = tm!(st, ["Layout.Same" m t part]);
    Some((part, tm!(st, [[fun same {0}] proof])))
}

/// Whether the parts `p` are none, or have no bytes and no alignment, as a
/// slot's `Uninit`. The kernel computes such parts, so a lemma about none
/// holds of them.
fn nothing(st: &Store, p: Tm) -> bool {
    if let Some([bytes, log, _, _]) = args_of(st, p, "Layout.placed") {
        return is_nat(st, bytes, "0") && is_nat(st, log, "0");
    }
    let part = args_of(st, p, "Layout.variant").or_else(|| args_of(st, p, "Layout.field"));
    part.is_some_and(|[_, before, l]| {
        nothing(st, before)
            && args_of(st, l, "Layout.whole").is_some_and(|[_, inner]| nothing(st, inner))
    })
}

/// The parts `p`, each plain, and a proof of `Layout.PartsSame` for the two:
/// none where they are plain.
fn plain_parts(st: &mut Store, m: Tm, p: Tm) -> Option<(Tm, Tm)> {
    let mut steps = vec![];
    let mut at = p;
    loop {
        let (place, [_, before, part]) = if let Some(args) = args_of(st, at, "Layout.field") {
            ("Layout.field", args)
        } else if let Some(args) = args_of(st, at, "Layout.variant") {
            ("Layout.variant", args)
        } else {
            break;
        };
        steps.push((place, before, part, plain(st, m, part)));
        at = before;
    }
    if steps.iter().all(|step| step.3.is_none()) {
        return None;
    }
    let mut done = (at, tm!(st, ["Layout.parts_refl" at]));
    for (place, before, part, found) in steps.into_iter().rev() {
        let (u, same) = found.unwrap_or_else(|| (part, tm!(st, ["Layout.same_refl" m part])));
        let lemma = mk::c(st, &format!("{place}_same"), &[]);
        let place = mk::c(st, place, &[]);
        let (q, all) = done;
        done = (
            tm!(st, [place m q u]),
            tm!(st, [lemma m before q part u all same]),
        );
    }
    Some(done)
}
