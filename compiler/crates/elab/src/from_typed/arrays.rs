//! The length of an array's contents in a goal (RFC 0031,
//! `types.logical.snapshot`).
//!
//! An array's snapshot is its list with the proof that its length is the
//! array's, so a goal that names `len(model(b))` for an array `b` of `n`
//! elements is the goal at `n`: a fact search has built in, as it has an
//! integer's range. Search solves the goal at `n`, and builds the proof
//! that the two lengths are one itself: the
//! array's snapshot's own proof, and, where the model maps each element to
//! its model, that mapping keeps a list's length, by the list's recursor.
//! The kernel checks both; no lemma is assumed.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::{self as k, array_list, array_range, list_len, list_ty};
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::terms::Store;

use super::term::{
    Along, Tm, abstract_term, app, args_of, each, has_loose, head_const, konst, plain_parts,
    rewrite_term, spine, tm,
};

/// The list of an array's snapshot `x`, as [`array_list`] builds it: the
/// element type, the length and `x`.
fn list_of_array(st: &mut Store, t: Tm) -> Option<[Tm; 3]> {
    let [list, range, x] = args_of(st, t, "PSigma.fst")?;
    let [e] = args_of(st, list, "List")?;
    let View::Lam { body, .. } = st.tm_view(range) else {
        return None;
    };
    let [_, _, n] = mk::spine(st, body).1[..] else {
        return None;
    };
    (array_list(st, e, n, x) == t).then_some([e, n, x])
}

/// `len(M, xs) = n` where `xs` is an array's list or its elements mapped
/// to their models, with its proof: `(n, proof)`. Where `xs` maps a list
/// that is no array's, `n` is that list's length. `len` is the prelude's
/// `List.length`, or a function the kernel computes to it at `M` and `xs`
/// (std's `len`, an ordinary logic fn with the same recursion).
fn array_length(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<(Tm, Tm)> {
    let (_, _, args) = spine(st, t)?;
    let [m, xs] = args[..] else {
        return None;
    };
    let is_length = |st: &mut Store| {
        let len = list_len(st, m, xs);
        super::search::same(kern, st, l, t, len)
    };
    if let Some([e, n, x]) = list_of_array(st, xs) {
        return (m == e && is_length(st)).then(|| (n, snd(st, e, n, x)));
    }
    // A second write may reuse an index bound from before the first.
    // Peel off the rebuilt snapshot and transport the bound along
    // the checked length theorem, without assuming that contents agree.
    if head_const(st, t) == Some("List.length") {
        let list = args_of(st, xs, "PSigma.fst")
            .and_then(|[_, _, pair]| args_of(st, pair, "PSigma.mk"))
            .map_or(xs, |[_, _, list, _]| list);
        if let Some([e, old, i, f]) = args_of(st, list, "List.modify")
            && e == m
        {
            let h = tm!(st, ["List.length_modify" m old i f]);
            return Some((list_len(st, m, old), h));
        }
        if let Some([e, old, lo, hi, part]) = args_of(st, list, "List.splice")
            && e == m
        {
            let written = tm!(st, ["List.take" m ["Nat.sub" hi lo] part]);
            let h = tm!(st, ["List.length_overwrite" m written old lo]);
            return Some((list_len(st, m, old), h));
        }
    }
    // `map f (list of x)`
    let [e, _, _, cons, inner] = args_of(st, xs, "List.rec")?;
    let f = mapped_fn(st, cons)?;
    if k::list_map(st, e, m, f, inner) != xs || !is_length(st) {
        return None;
    }
    // len M (map f l) = len E l
    let kept = map_keeps_length(st, e, m, f);
    let kept = mk::app(st, kept, inner);
    let inner_len = list_len(st, e, inner);
    // a list that is no array's (a slice's elements): its mapped list
    // is as long as it is, the length a slice's `len` states
    // (`core.check.len`)
    let Some([e2, n, x]) = list_of_array(st, inner) else {
        return Some((inner_len, kept));
    };
    if e2 != e {
        return None;
    }
    // then = n
    let nat = konst(st, "Nat");
    let body = {
        let t = c::terms::shift(st, t, 2);
        tm!(st, ["Eq" @[1] nat t {1}])
    };
    let h = snd(st, e, n, x);
    let proof = Along::new(nat, inner_len, n, h).forward(st, body, kept);
    Some((n, proof))
}

/// The function [`k::list_map`] applies to each element, from its `cons`
/// case `fun x r ih => cons M (f x) ih`.
fn mapped_fn(st: &Store, cons: Tm) -> Option<Tm> {
    let mut body = cons;
    for _ in 0..3 {
        let View::Lam { body: inner, .. } = st.tm_view(body) else {
            return None;
        };
        body = inner;
    }
    let [_, fx, _] = args_of(st, body, "List.Cons")?;
    let (f, x) = app(st, fx)?;
    (st.tm_view(x) == View::Bound { i: 2 }).then_some(f)
}

/// `PSigma.snd`: an array snapshot's proof that its list has its length.
fn snd(st: &mut Store, e: Tm, n: Tm, x: Tm) -> Tm {
    let (list, range) = (list_ty(st, e), array_range(st, e, n));
    tm!(st, ["PSigma.snd" @[1, 0] list range x])
}

/// `fun xs => _ : len M (map f xs) = len E xs`, by the list's recursor:
/// both are `0` at `nil`, and at `cons x r` each is one more than at `r`,
/// so the hypothesis at `r` carries over. `e`, `m` and `f` are closed.
fn map_keeps_length(st: &mut Store, e: Tm, m: Tm, f: Tm) -> Tm {
    let (nat, one, list) = (konst(st, "Nat"), mk::nat(st, 1), list_ty(st, e));
    // `len M (map f xs)` and `len E xs` at `xs` bound `i` binders out
    let lengths = |st: &mut Store, i: u32| {
        let xs = mk::bound(st, i);
        let mapped = k::list_map(st, e, m, f, xs);
        (list_len(st, m, mapped), list_len(st, e, xs))
    };
    let (mapped, len) = lengths(st, 0);
    let claim = tm!(st, ["Eq" @[1] nat mapped len]);
    // under `x`, `r`, `ih : claim(r)`: from `ih`, the claim at `cons x r`,
    // which computes to `len M (map f r) + 1 = len E r + 1`
    let (lhs, rhs) = lengths(st, 1);
    let body = {
        let lhs = c::terms::shift(st, lhs, 2);
        tm!(st, ["Eq" @[1] nat ["Nat.add" lhs one] ["Nat.add" {1} one]])
    };
    let refl = tm!(st, ["Eq.refl" @[1] nat ["Nat.add" lhs one]]);
    let ih = mk::bound(st, 0);
    let cons_case = Along::new(nat, lhs, rhs, ih).forward(st, body, refl);
    let zero = mk::nat(st, 0);
    tm!(st, [fun list ["List.rec" @[0] e
        [fun list claim]
        ["Eq.refl" @[1] nat zero]
        [fun e [fun list [fun claim cons_case]]]
        {0}]])
}

/// `goal` with each `len(model(b))` of an array `b` replaced by its
/// length, and the way back: `prove` is given the goal at the lengths and
/// returns its proof, from which this builds the proof of `goal`. `None`
/// where there is no such length, or no proof.
pub(super) fn at_lengths(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    prove: &mut dyn FnMut(&mut Store, Tm) -> Option<Tm>,
) -> Option<Tm> {
    let mut moved: Vec<(Along, Tm)> = vec![];
    let mut at = goal;
    while let Some(e) = find(kern, st, l, at) {
        moved.push((e, abstract_term(st, at, e.t, 1)?));
        at = rewrite_term(st, at, e.t, e.v)?;
    }
    if moved.is_empty() {
        return None;
    }
    let p = prove(st, at)?;
    Some(
        moved
            .into_iter()
            .rev()
            .fold(p, |p, (e, body)| e.transport(st, body, p)),
    )
}

/// The first `len(..)` of an array's contents in `t` with no loose binder,
/// with its length.
fn find(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Along> {
    let parts = |st: &Store, t: Tm| match st.tm_view(t) {
        View::LetE { ty, value, body } => vec![ty, value, body],
        _ => plain_parts(st, t),
    };
    // a length is a constant applied to an element type and a list
    let mut lengths = vec![];
    each(st, t, parts, &mut |t| {
        if app(st, t).is_some_and(|(f, _)| app(st, f).is_some())
            && head_const(st, t).is_some()
            && !has_loose(st, t)
        {
            lengths.push(t);
        }
        false
    });
    lengths.into_iter().find_map(|t| {
        let (n, h) = array_length(kern, st, l, t)?;
        let nat = konst(st, "Nat");
        Some(Along::new(nat, t, n, h))
    })
}
