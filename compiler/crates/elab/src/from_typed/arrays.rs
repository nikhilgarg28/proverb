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
use proverb_core::chapter13::kernel as k;

use super::holes::shift;
use super::search::{abstract_term, transport};

fn spine(t: &c::Tm) -> (&c::Tm, Vec<&c::Tm>) {
    let mut args = vec![];
    let mut f = t;
    while let c::Tm::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    (f, args)
}

fn is_const(t: &c::Tm, name: &str) -> bool {
    matches!(t, c::Tm::Const { name: n, .. } if n == name)
}

/// The list of an array's snapshot `x`, as `k::array_list` builds it: the
/// element type, the length and `x`.
fn array_list(t: &c::Tm) -> Option<(c::Tm, c::Tm, c::Tm)> {
    let (head, args) = spine(t);
    if !is_const(head, "PSigma.fst") {
        return None;
    }
    let [list, range, x] = args[..] else {
        return None;
    };
    let (lh, la) = spine(list);
    let [e] = la[..] else {
        return None;
    };
    if !is_const(lh, "List") {
        return None;
    }
    let c::Tm::Lam { body, .. } = range else {
        return None;
    };
    let (_, eq) = spine(body);
    let [_, _, n] = eq[..] else {
        return None;
    };
    let rebuilt = k::array_list(e.clone(), n.clone(), x.clone());
    (rebuilt == *t).then(|| (e.clone(), n.clone(), x.clone()))
}

/// `len(M, xs) = n` where `xs` is an array's list or its elements mapped
/// to their models, with its proof: `(n, proof)`. `len` is the prelude's
/// `List.length`, or a function the kernel computes to it at `M` and `xs`
/// (std's `len`, an ordinary logic fn with the same recursion).
fn array_length(
    kern: &k::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::Tm,
) -> Option<(c::Tm, c::Tm)> {
    let (head, args) = spine(t);
    if !matches!(head, c::Tm::Const { .. }) {
        return None;
    }
    let [m, xs] = args[..] else {
        return None;
    };
    let is_length =
        || is_const(head, "List.length") || kern.same(l, t, &k::list_len(m.clone(), xs.clone()));
    if let Some((e, n, x)) = array_list(xs) {
        return (*m == e && is_length()).then(|| (n.clone(), snd(&e, &n, &x)));
    }
    // `map f (list of x)`
    let (rh, ra) = spine(xs);
    if !is_const(rh, "List.rec") {
        return None;
    }
    let [e, _, _, cons, inner] = ra[..] else {
        return None;
    };
    let (e2, n, x) = array_list(inner)?;
    if e2 != *e {
        return None;
    }
    let f = mapped_fn(cons)?;
    if k::list_map(e.clone(), m.clone(), f.clone(), inner.clone()) != *xs || !is_length() {
        return None;
    }
    // len M (map f l) = len E l, then = n
    let kept = c::Tm::App {
        f: Box::new(map_keeps_length(e, m, &f)),
        a: Box::new(inner.clone()),
    };
    let nat = k::c("Nat", &[]);
    let motive = c::Tm::Lam {
        domain: Box::new(nat.clone()),
        body: Box::new(c::Tm::Lam {
            domain: Box::new(k::eq(
                nat.clone(),
                k::list_len(e.clone(), inner.clone()),
                c::Tm::Bound { i: 0 },
            )),
            body: Box::new(k::eq(nat.clone(), shift(t, 2), c::Tm::Bound { i: 1 })),
        }),
    };
    let proof = k::apps(
        k::c("Eq.rec", &[0, 1]),
        [
            nat,
            k::list_len(e.clone(), inner.clone()),
            motive,
            kept,
            n.clone(),
            snd(e, &n, &x),
        ],
    );
    Some((n, proof))
}

/// The function `k::list_map` applies to each element, from its `cons`
/// case `fun x r ih => cons M (f x) ih`.
fn mapped_fn(cons: &c::Tm) -> Option<c::Tm> {
    let c::Tm::Lam { body, .. } = cons else {
        return None;
    };
    let c::Tm::Lam { body, .. } = &**body else {
        return None;
    };
    let c::Tm::Lam { body, .. } = &**body else {
        return None;
    };
    let (head, args) = spine(body);
    if !is_const(head, "List.Cons") {
        return None;
    }
    let [_, fx, _] = args[..] else {
        return None;
    };
    match fx {
        c::Tm::App { f, a } if **a == (c::Tm::Bound { i: 2 }) => Some((**f).clone()),
        _ => None,
    }
}

/// `PSigma.snd`: an array snapshot's proof that its list has its length.
fn snd(e: &c::Tm, n: &c::Tm, x: &c::Tm) -> c::Tm {
    k::apps(
        k::c("PSigma.snd", &[1, 0]),
        [
            k::list_ty(e.clone()),
            k::array_range(e.clone(), n.clone()),
            x.clone(),
        ],
    )
}

/// `fun xs => _ : len M (map f xs) = len E xs`, by the list's recursor:
/// both are `0` at `nil`, and at `cons x r` each is one more than at `r`,
/// so the hypothesis at `r` carries over. `e`, `m` and `f` are closed.
fn map_keeps_length(e: &c::Tm, m: &c::Tm, f: &c::Tm) -> c::Tm {
    let nat = || k::c("Nat", &[]);
    let b = |i: u32| c::Tm::Bound { i };
    let lam = |domain: c::Tm, body: c::Tm| c::Tm::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let mapped_len =
        |xs: c::Tm| k::list_len(m.clone(), k::list_map(e.clone(), m.clone(), f.clone(), xs));
    let claim = |xs: c::Tm| k::eq(nat(), mapped_len(xs.clone()), k::list_len(e.clone(), xs));
    let succ = |t: c::Tm| k::apps(k::c("Nat.add", &[]), [t, k::nat(1)]);
    // under `x`, `r`, `ih : claim(r)`: from `ih`, the claim at `cons x r`,
    // which computes to `len M (map f r) + 1 = len E r + 1`
    let lhs = mapped_len(b(1));
    let motive = lam(
        nat(),
        lam(
            k::eq(nat(), shift(&lhs, 1), b(0)),
            k::eq(nat(), succ(shift(&lhs, 2)), succ(b(1))),
        ),
    );
    let cons_case = k::apps(
        k::c("Eq.rec", &[0, 1]),
        [
            nat(),
            lhs.clone(),
            motive,
            k::apps(k::c("Eq.refl", &[1]), [nat(), succ(lhs.clone())]),
            k::list_len(e.clone(), b(1)),
            b(0),
        ],
    );
    lam(
        k::list_ty(e.clone()),
        k::apps(
            k::c("List.rec", &[0]),
            [
                e.clone(),
                lam(k::list_ty(e.clone()), claim(b(0))),
                k::apps(k::c("Eq.refl", &[1]), [nat(), k::nat(0)]),
                lam(
                    e.clone(),
                    lam(k::list_ty(e.clone()), lam(claim(b(0)), cons_case)),
                ),
                b(0),
            ],
        ),
    )
}

/// `goal` with each `len(model(b))` of an array `b` replaced by its
/// length, and the way back: `prove` is given the goal at the lengths and
/// returns its proof, from which this builds the proof of `goal`.
pub(super) fn at_lengths<E>(
    kern: &k::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
    prove: &mut dyn FnMut(c::Tm) -> Result<c::Tm, E>,
) -> Option<Result<c::Tm, E>> {
    let (len, n, h) = find(kern, l, goal)?;
    let body = abstract_term(&shift(goal, 2), &len, 1)?;
    let at_n = super::holes::instantiate(&abstract_term(&shift(goal, 1), &len, 0)?, &n);
    let p = match at_lengths(kern, l, &at_n, prove) {
        Some(p) => p,
        None => prove(at_n),
    };
    Some(p.map(|p| transport(&k::c("Nat", &[]), &len, &n, &h, body, p)))
}

/// The first `len(..)` of an array's contents in `t` with no loose binder.
fn find(
    kern: &k::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::Tm,
) -> Option<(c::Tm, c::Tm, c::Tm)> {
    let find = |t| find(kern, l, t);
    if !has_loose(t)
        && let Some((n, h)) = array_length(kern, l, t)
    {
        return Some((t.clone(), n, h));
    }
    match t {
        c::Tm::App { f, a } => find(f).or_else(|| find(a)),
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            find(domain).or_else(|| find(body))
        }
        c::Tm::LetE { ty, value, body } => find(ty).or_else(|| find(value)).or_else(|| find(body)),
        _ => None,
    }
}

/// `t` names a binder it is found under.
fn has_loose(t: &c::Tm) -> bool {
    let loose = std::cell::Cell::new(false);
    super::holes::map_free(t, 0, &|j, d| {
        loose.set(true);
        c::Tm::Bound { i: j + d }
    });
    loose.get()
}
