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
use proverb_core::chapter13::tree as t_;
use proverb_store::terms::Store;

use super::holes::shift;
use super::search::{abstract_term, transport};

fn spine(t: &c::TmTree) -> (&c::TmTree, Vec<&c::TmTree>) {
    let mut args = vec![];
    let mut f = t;
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    (f, args)
}

fn is_const(t: &c::TmTree, name: &str) -> bool {
    matches!(t, c::TmTree::Const { name: n, .. } if n == name)
}

/// The list of an array's snapshot `x`, as `t_::array_list` builds it: the
/// element type, the length and `x`.
fn array_list(t: &c::TmTree) -> Option<(c::TmTree, c::TmTree, c::TmTree)> {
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
    let c::TmTree::Lam { body, .. } = range else {
        return None;
    };
    let (_, eq) = spine(body);
    let [_, _, n] = eq[..] else {
        return None;
    };
    let rebuilt = t_::array_list(e.clone(), n.clone(), x.clone());
    (rebuilt == *t).then(|| (e.clone(), n.clone(), x.clone()))
}

/// A checked length equation for a concrete subrange or for the
/// previous snapshot of a slice after an element write.
pub(super) fn slice_length(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree)> {
    let (length, args) = spine(t);
    let [m, xs] = args[..] else { return None };
    if !is_const(length, "List.length") {
        return None;
    }
    let (op, parts) = spine(projected(xs));
    // A concrete subrange can use the same bounded proof search
    // as an array literal. Require conversion, since an abstract
    // underlying list need not compute to the suggested length.
    if is_const(op, "List.drop")
        && let [_, lo, prefix] = parts[..]
        && let (take, args) = spine(prefix)
        && is_const(take, "List.take")
        && let [_, hi, _] = args[..]
        && let (c::TmTree::Nat { n: lo }, c::TmTree::Nat { n: hi }) = (projected(lo), projected(hi))
    {
        let size = t_::nat(hi.parse::<u128>().ok()?.checked_sub(lo.parse().ok()?)?);
        if super::search::same(kern, st, l, t, &size) {
            let proof = t_::apps(t_::c("Eq.refl", &[1]), [t_::c("Nat", &[]), size.clone()]);
            return Some((size, proof));
        }
    }
    let (lemma, old) = match parts[..] {
        [e, old, _, _] if e == m && is_const(op, "List.modify") => ("List.length_modify", old),
        [e, old, _, _, _] if e == m && is_const(op, "List.splice") => ("List.length_splice", old),
        _ => return None,
    };
    Some((
        t_::list_len(m.clone(), old.clone()),
        t_::apps(t_::c(lemma, &[]), parts.into_iter().cloned()),
    ))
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
    t: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree)> {
    let (head, args) = spine(t);
    if !matches!(head, c::TmTree::Const { .. }) {
        return None;
    }
    let [m, xs] = args[..] else {
        return None;
    };
    let is_length = |st: &mut Store| {
        is_const(head, "List.length")
            || super::search::same(kern, st, l, t, &t_::list_len(m.clone(), xs.clone()))
    };
    if let Some((e, n, x)) = array_list(xs) {
        return (*m == e && is_length(st)).then(|| (n.clone(), snd(&e, &n, &x)));
    }
    // A slice keeps its length on an element write. Its snapshot
    // only carries a size bound, so transport along the length lemma.
    if is_const(head, "List.length")
        && let Some(pair) = slice_length(kern, st, l, t)
    {
        return Some(pair);
    }
    // `map f (list of x)`
    let (rh, ra) = spine(xs);
    if !is_const(rh, "List.rec") {
        return None;
    }
    let [e, _, _, cons, inner] = ra[..] else {
        return None;
    };
    let f = mapped_fn(cons)?;
    if t_::list_map(e.clone(), m.clone(), f.clone(), inner.clone()) != *xs || !is_length(st) {
        return None;
    }
    // len M (map f l) = len E l
    let kept = c::TmTree::App {
        f: Box::new(map_keeps_length(e, m, &f)),
        a: Box::new(inner.clone()),
    };
    // a list that is no array's (a slice's elements): its mapped list
    // is as long as it is, the length a slice's `len` states
    // (`core.check.len`)
    let Some((e2, n, x)) = array_list(inner) else {
        return Some((t_::list_len(e.clone(), inner.clone()), kept));
    };
    if e2 != *e {
        return None;
    }
    // then = n
    let nat = t_::c("Nat", &[]);
    let motive = c::TmTree::Lam {
        domain: Box::new(nat.clone()),
        body: Box::new(c::TmTree::Lam {
            domain: Box::new(t_::eq(
                nat.clone(),
                t_::list_len(e.clone(), inner.clone()),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(t_::eq(nat.clone(), shift(t, 2), c::TmTree::Bound { i: 1 })),
        }),
    };
    let proof = t_::apps(
        t_::c("Eq.rec", &[0, 1]),
        [
            nat,
            t_::list_len(e.clone(), inner.clone()),
            motive,
            kept,
            n.clone(),
            snd(e, &n, &x),
        ],
    );
    Some((n, proof))
}

/// The function `t_::list_map` applies to each element, from its `cons`
/// case `fun x r ih => cons M (f x) ih`.
fn mapped_fn(cons: &c::TmTree) -> Option<c::TmTree> {
    let c::TmTree::Lam { body, .. } = cons else {
        return None;
    };
    let c::TmTree::Lam { body, .. } = &**body else {
        return None;
    };
    let c::TmTree::Lam { body, .. } = &**body else {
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
        c::TmTree::App { f, a } if **a == (c::TmTree::Bound { i: 2 }) => Some((**f).clone()),
        _ => None,
    }
}

/// `PSigma.snd`: an array snapshot's proof that its list has its length.
fn snd(e: &c::TmTree, n: &c::TmTree, x: &c::TmTree) -> c::TmTree {
    t_::apps(
        t_::c("PSigma.snd", &[1, 0]),
        [
            t_::list_ty(e.clone()),
            t_::array_range(e.clone(), n.clone()),
            x.clone(),
        ],
    )
}

/// A literal subscript into a fixed array, with the same length transport
/// as Kernel::elem. The kernel checks both the bound and the projection.
pub(super) fn literal_element(e: c::TmTree, x: c::TmTree, i: u128, n: u128) -> Option<c::TmTree> {
    if i >= n {
        return None;
    }
    let h = t_::apps(
        t_::c("Nat.le_add", &[]),
        [t_::nat(i + 1), t_::nat(n - i - 1)],
    );
    Some(element(e, x, t_::nat(i), t_::nat(n), h))
}

/// Project first, then take the model, including for a symbolic index.
/// The supplied proof must establish i < n in the current telescope.
pub(super) fn element(
    e: c::TmTree,
    x: c::TmTree,
    i: c::TmTree,
    n: c::TmTree,
    h: c::TmTree,
) -> c::TmTree {
    let xs = t_::array_list(e.clone(), n.clone(), x.clone());
    let len = snd(&e, &n, &x);
    let bound = t_::apps(
        t_::c("List.index_lt", &[]),
        [e.clone(), xs.clone(), i.clone(), n, h, len],
    );
    t_::apps(t_::c("List.get", &[]), [e, xs, i, bound])
}

/// `fun xs => _ : len M (map f xs) = len E xs`, by the list's recursor:
/// both are `0` at `nil`, and at `cons x r` each is one more than at `r`,
/// so the hypothesis at `r` carries over. `e`, `m` and `f` are closed.
fn map_keeps_length(e: &c::TmTree, m: &c::TmTree, f: &c::TmTree) -> c::TmTree {
    let nat = || t_::c("Nat", &[]);
    let b = |i: u32| c::TmTree::Bound { i };
    let lam = |domain: c::TmTree, body: c::TmTree| c::TmTree::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let mapped_len =
        |xs: c::TmTree| t_::list_len(m.clone(), t_::list_map(e.clone(), m.clone(), f.clone(), xs));
    let claim = |xs: c::TmTree| t_::eq(nat(), mapped_len(xs.clone()), t_::list_len(e.clone(), xs));
    let succ = |t: c::TmTree| t_::apps(t_::c("Nat.add", &[]), [t, t_::nat(1)]);
    // under `x`, `r`, `ih : claim(r)`: from `ih`, the claim at `cons x r`,
    // which computes to `len M (map f r) + 1 = len E r + 1`
    let lhs = mapped_len(b(1));
    let motive = lam(
        nat(),
        lam(
            t_::eq(nat(), shift(&lhs, 1), b(0)),
            t_::eq(nat(), succ(shift(&lhs, 2)), succ(b(1))),
        ),
    );
    let cons_case = t_::apps(
        t_::c("Eq.rec", &[0, 1]),
        [
            nat(),
            lhs.clone(),
            motive,
            t_::apps(t_::c("Eq.refl", &[1]), [nat(), succ(lhs.clone())]),
            t_::list_len(e.clone(), b(1)),
            b(0),
        ],
    );
    lam(
        t_::list_ty(e.clone()),
        t_::apps(
            t_::c("List.rec", &[0]),
            [
                e.clone(),
                lam(t_::list_ty(e.clone()), claim(b(0))),
                t_::apps(t_::c("Eq.refl", &[1]), [nat(), t_::nat(0)]),
                lam(
                    e.clone(),
                    lam(t_::list_ty(e.clone()), lam(claim(b(0)), cons_case)),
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    prove: &mut dyn FnMut(&mut Store, c::TmTree) -> Result<c::TmTree, E>,
) -> Option<Result<c::TmTree, E>> {
    let (len, n, h) = find(kern, st, l, goal)?;
    let body = abstract_term(&shift(goal, 2), &len, 1)?;
    let at_n = super::holes::instantiate(&abstract_term(&shift(goal, 1), &len, 0)?, &n);
    let p = match at_lengths(kern, st, l, &at_n, prove) {
        Some(p) => p,
        None => prove(st, at_n),
    };
    // For a concrete range this is conversion. Abstracting the
    // length in an Eq.rec motive would detach a dependent List.get
    // from the only bound under which it is well typed.
    if is_const(spine(&h).0, "Eq.refl") {
        return Some(p);
    }
    Some(p.map(|p| transport(&t_::c("Nat", &[]), &len, &n, &h, body, p)))
}

/// The first `len(..)` of an array's contents in `t` with no loose binder.
fn find(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree, c::TmTree)> {
    if !has_loose(t)
        && let Some((n, h)) = array_length(kern, st, l, t)
    {
        return Some((t.clone(), n, h));
    }
    let mut find = |t| find(kern, st, l, t);
    match t {
        c::TmTree::App { f, a } => find(f).or_else(|| find(a)),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            find(domain).or_else(|| find(body))
        }
        c::TmTree::LetE { ty, value, body } => {
            find(ty).or_else(|| find(value)).or_else(|| find(body))
        }
        _ => None,
    }
}

/// `t` names a binder it is found under.
fn has_loose(t: &c::TmTree) -> bool {
    let loose = std::cell::Cell::new(false);
    super::holes::map_free(t, 0, &|j, d| {
        loose.set(true);
        c::TmTree::Bound { i: j + d }
    });
    loose.get()
}

/// Expose only constructor projections. In particular, do not unfold
/// List.modify on an abstract list. The equalities used below must still
/// convert in the kernel.
fn projected(t: &c::TmTree) -> &c::TmTree {
    use c::TmTree as T;
    if let T::Field { t: record, f } = t {
        let mut r = projected(record);
        while let T::SetField {
            t: base,
            f: field,
            v,
        } = r
        {
            if field == f {
                return projected(v);
            }
            r = projected(base);
        }
        if let T::Record {
            s: c::ShapeTree::Record { fields, .. },
            values,
        } = r
            && let Some(i) = fields.iter().position(|(name, _)| name == f)
            && let Some(v) = values.get(i)
        {
            return projected(v);
        }
    }
    if let T::App { .. } = t {
        let (head, args) = spine(t);
        if is_const(head, "PSigma.fst")
            && let [_, _, pair] = args[..]
        {
            let (ctor, values) = spine(projected(pair));
            if is_const(ctor, "PSigma.mk")
                && let [_, _, fst, _] = values[..]
            {
                return projected(fst);
            }
        }
    }
    t
}

/// A non-Copy empty slot is constructed once per element. Its snapshot
/// is a literal list of equal values. Recognize the entire list before
/// using the same lemma as for a repeated value. Only the proof uses
/// replicate, and the kernel must convert it to the original list.
fn uniform_list(list: &c::TmTree) -> Option<(c::TmTree, &c::TmTree)> {
    let (head, args) = spine(list);
    let [elem, x, xs] = args[..] else { return None };
    if is_const(head, "List.replicate") {
        return Some((x.clone(), xs));
    }
    if !is_const(head, "List.Cons") {
        return None;
    }
    let mut tail = xs;
    let mut n = 1;
    loop {
        let (head, args) = spine(tail);
        match args[..] {
            [e] if is_const(head, "List.Nil") && e == elem => return Some((t_::nat(n), x)),
            [e, y, rest] if is_const(head, "List.Cons") && e == elem && y == x => {
                n += 1;
                tail = rest;
            }
            _ => return None,
        }
    }
}

/// A tag test or a payload equation on a subscript after a write.
/// A write replaces just its own element. The prelude proof rewrites
/// the read, even when the initial list came from a call and is opaque.
pub(super) fn after_write(
    goal: &c::TmTree,
    prove: &mut dyn FnMut(c::TmTree) -> Option<c::TmTree>,
) -> Option<c::TmTree> {
    use c::TmTree as T;
    let (head, args) = spine(goal);
    let mut target = match args[..] {
        [_, T::Cases { t, .. }, _] => &**t,
        // For a postcondition such as data[0] === Slot::Full(x), the
        // projection is already the left side of the equation. Reuse
        // the same checked get_modify proof, including the disjoint case.
        [_, lhs, _] if is_const(head, "Eq") => lhs,
        _ => return None,
    };
    // A source equality compares models. Find the underlying snapshot
    // and transport within the original goal, retaining all projections.
    loop {
        match target {
            T::Field { t, f } => {
                // An indexed field write updates one record in the list.
                // After get_modify, a read of its sibling still refers to
                // the old element. Follow that projection to locate the
                // next get, retaining the entire goal for transport.
                target = t;
                while let T::SetField {
                    t: base,
                    f: changed,
                    v,
                } = target
                {
                    if changed == f {
                        target = v;
                        break;
                    }
                    target = base;
                }
            }
            T::Model { t, .. } => target = t,
            T::Variant { values, .. } if values.len() == 1 => target = &values[0],
            T::App { .. } => {
                let (head, args) = spine(target);
                if is_const(head, "PSigma.fst")
                    && let [_, _, value] = args[..]
                {
                    target = value;
                } else {
                    break;
                }
            }
            _ => return None,
        }
    }
    let (get, args) = spine(target);
    let [e, list, j, h] = args[..] else {
        return None;
    };
    if !is_const(get, "List.get") || has_loose(target) {
        return None;
    }
    let list = projected(list);
    if let Some((n, v)) = uniform_list(list) {
        let equation = t_::apps(
            t_::c("List.get_replicate", &[]),
            [e.clone(), n, v.clone(), j.clone(), h.clone()],
        );
        let body = abstract_term(&shift(goal, 2), target, 1)?;
        let open = abstract_term(&shift(goal, 1), target, 0)?;
        let proof = prove(super::holes::instantiate(&open, v))?;
        return Some(transport(e, target, v, &equation, body, proof));
    }
    let (modify, args) = spine(list);
    if is_const(modify, "List.splice")
        && let [_, parent, lo, hi, replacement] = args[..]
    {
        // Read in the parent's coordinate system. Inside the interval
        // both bounds and the translated index into the final slice
        // must be proved. Outside, a proof on either side suffices.
        let args = [
            e.clone(),
            parent.clone(),
            lo.clone(),
            hi.clone(),
            replacement.clone(),
            j.clone(),
            h.clone(),
        ];
        let old_bound = t_::apps(t_::c("List.before_splice", &[]), args.clone());
        let before = || {
            t_::apps(
                t_::c("List.get", &[]),
                [e.clone(), parent.clone(), j.clone(), old_bound.clone()],
            )
        };
        let (lemma, evidence, value) = if let Some(p) = prove(t_::nat_lt(j.clone(), lo.clone())) {
            ("List.get_splice_left", vec![p], before())
        } else if let Some(p) = prove(t_::nat_le(hi.clone(), j.clone())) {
            ("List.get_splice_right", vec![p], before())
        } else {
            let above = prove(t_::nat_le(lo.clone(), j.clone()))?;
            let below = prove(t_::nat_lt(j.clone(), hi.clone()))?;
            let offset = match (projected(j), projected(lo)) {
                (T::Nat { n: j }, T::Nat { n: lo }) => {
                    t_::nat(j.parse::<u128>().ok()?.checked_sub(lo.parse().ok()?)?)
                }
                _ => t_::apps(t_::c("Nat.sub", &[]), [j.clone(), lo.clone()]),
            };
            let length = t_::list_len(e.clone(), replacement.clone());
            let bound = prove(t_::nat_lt(offset.clone(), length))?;
            let updated = t_::apps(
                t_::c("List.get", &[]),
                [e.clone(), replacement.clone(), offset, bound.clone()],
            );
            ("List.get_splice_inside", vec![above, below, bound], updated)
        };
        let equation = t_::apps(
            t_::app(t_::apps(t_::c(lemma, &[]), args), old_bound),
            evidence,
        );
        let body = abstract_term(&shift(goal, 2), target, 1)?;
        let open = abstract_term(&shift(goal, 1), target, 0)?;
        let proof = prove(super::holes::instantiate(&open, &value))?;
        return Some(transport(e, target, &value, &equation, body, proof));
    }
    let [_, xs, i, f] = args[..] else { return None };
    if !is_const(modify, "List.modify") {
        return None;
    }
    // When both indices reduce to numerals, get_modify computes
    // directly. For symbolic indices supply actual evidence to one
    // of the two specialized prelude lemmas. A syntactic mismatch
    // alone never tells us the two places are disjoint.
    let mut split = false;
    let (same, evidence) = match (projected(i), projected(j)) {
        (T::Nat { n: write }, T::Nat { n: read }) => (write == read, None),
        _ => {
            let equality = t_::eq(t_::c("Nat", &[]), i.clone(), j.clone());
            if let Some(h) = prove(equality.clone()) {
                (true, Some(("List.get_same", h)))
            } else if let Some(h) = prove(t_::not_prop(equality)) {
                (false, Some(("List.get_other", h)))
            } else if matches!(j,T::Var {x} if x.starts_with("$intro")) {
                split = true;
                (false, None)
            } else {
                return None;
            }
        }
    };
    let args = [
        e.clone(),
        xs.clone(),
        i.clone(),
        f.clone(),
        j.clone(),
        h.clone(),
    ];
    let bound = t_::apps(t_::c("List.before_modify", &[]), args.clone());
    let old = t_::apps(
        t_::c("List.get", &[]),
        [e.clone(), xs.clone(), j.clone(), bound.clone()],
    );
    // Inside a quantified postcondition j can be either the updated
    // position or an old one. Prove both smaller read goals separately.
    // Bool.rec on Nat.beq is a proof term only. It emits no runtime test.
    let body = abstract_term(&shift(goal, 2), target, 1)?;
    let open = abstract_term(&shift(goal, 1), target, 0)?;
    if split {
        let eq = t_::eq(t_::c("Nat", &[]), i.clone(), j.clone());
        let decision = t_::apps(t_::c("Nat.beq", &[]), [i.clone(), j.clone()]);
        let is = |b| t_::eq(t_::bool_ty(), decision.clone(), b);
        let pi = |d, b| T::Pi {
            domain: Box::new(d),
            body: Box::new(b),
        };
        let motive = t_::lam(t_::bool_ty(), pi(is(t_::bound(0)), shift(goal, 2)));
        let mut branch = |same: bool| {
            let (value, condition, decision_rule, read_rule, tag) = if same {
                let T::Lam { body, .. } = f else { return None };
                (
                    super::holes::instantiate(body, &old),
                    eq.clone(),
                    "Nat.beq.sound",
                    "List.get_same",
                    "Bool.true",
                )
            } else {
                (
                    old.clone(),
                    t_::not_prop(eq.clone()),
                    "Nat.beq.refute",
                    "List.get_other",
                    "Bool.false",
                )
            };
            let smaller = super::holes::instantiate(&open, &value);
            let proof = prove(pi(condition.clone(), shift(&smaller, 1)))?;
            let evidence = t_::apps(
                t_::c(decision_rule, &[]),
                [i.clone(), j.clone(), t_::bound(0)],
            );
            let argument = t_::var("$at_index");
            let h = t_::apps(
                t_::apps(t_::c(read_rule, &[]), args.clone()),
                [bound.clone(), argument.clone()],
            );
            let term = transport(
                e,
                target,
                &value,
                &h,
                body.clone(),
                t_::app(proof, argument),
            );
            let result = super::search::abstract_var(&term, "$at_index", 0)?;
            Some(t_::lam(
                is(t_::c(tag, &[])),
                t_::app(t_::lam(condition, result), evidence),
            ))
        };
        let refl = t_::apps(t_::c("Eq.refl", &[1]), [t_::bool_ty(), decision.clone()]);
        return Some(t_::apps(
            t_::c("Bool.rec", &[0]),
            [motive, branch(false)?, branch(true)?, decision, refl],
        ));
    }
    let value = if same {
        let T::Lam { body, .. } = f else { return None };
        super::holes::instantiate(body, &old)
    } else {
        old
    };
    let equation = match evidence {
        None => t_::app(t_::apps(t_::c("List.get_modify", &[]), args), bound),
        Some((lemma, proof)) => t_::apps(t_::apps(t_::c(lemma, &[]), args), [bound, proof]),
    };
    let p = prove(super::holes::instantiate(&open, &value))?;
    Some(transport(e, target, &value, &equation, body, p))
}
