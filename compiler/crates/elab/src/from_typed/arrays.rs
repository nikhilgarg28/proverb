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
use proverb_core::chapter13::kernel::{self as k, array_list, array_range, list_ty};
use proverb_core::chapter13::terms::{ShapeView, Terms, TmIds, View, mk};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store};

use super::term::{
    Along, At, Sought, Tm, args_of, arity, each, has_loose, head_const, konst, lets, occurs,
    plain_parts, replace, spine, split_last, tm, under,
};

/// Read a repeated element even when the length and index are variables.
/// Construct a proof by induction on the length and cases on the index.
/// The two successor cases reduce by the definitions of List.get and
/// List.replicate. The kernel checks the proof like any other equation.
pub(super) fn repeated_element(st: &mut Store, t: Tm) -> Option<(Tm, At, Tm)> {
    let [e, mut list, i, h] = args_of(st, t, "List.get")?;
    if let Some([_, _, pair]) = args_of(st, list, "PSigma.fst")
        && let Some([_, _, xs, _]) = args_of(st, pair, "PSigma.mk")
    {
        list = xs;
    }
    let [_, n, x] = args_of(st, list, WRITTEN)?;
    let (_, levels, _) = spine(st, list)?;
    let [u] = levels[..] else { return None };
    if has_loose(st, e) || has_loose(st, x) {
        return None;
    }
    let nat = konst(st, "Nat");
    let zero = mk::nat(st, 0);
    let copies = |st: &mut Store, k| tm!(st, ["List.replicate" @[u] e k x]);
    // In the context k, i, abstract h : i < length (replicate k x).
    let bound = |st: &mut Store, k, j| {
        let xs = copies(st, k);
        tm!(st, ["Nat.le" ["Nat.succ" j] ["List.length" @[u] e xs]])
    };
    let claim = |st: &mut Store, k| {
        let j = mk::bound(st, 0);
        let domain = bound(st, k, j);
        let k = c::terms::shift(st, k, 1);
        let xs = copies(st, k);
        tm!(st, [pi domain ["Eq" @[u] e ["List.get" @[u] e xs {1} {0}] x]])
    };
    let [i0, i1, _, _, _, i5] = [0, 1, 2, 3, 4, 5].map(|k| mk::bound(st, k));
    let [s1, s2, s3, s4] = [1, 2, 3, 4].map(|k| tm!(st, ["Nat.succ" {k}]));
    let motive = tm!(st, [fun nat [pi nat (claim(st, i1))]]);
    let impossible = tm!(st, ["Nat.not_succ_le_zero'" {1} {0}]);
    let empty = tm!(st, [fun nat [fun (bound(st, zero, i0))
        ["False.elim" @[0] [(c::terms::shift(st, motive, 2)) zero {1} {0}] impossible]]]);
    // Under k, ih and i, eliminate i. At zero the head is x.
    let goal = tm!(st, [fun nat (claim(st, s3))]);
    let head = tm!(st, [fun (bound(st, s2, zero)) ["Eq.refl" @[u] e x]]);
    // Under k, ih, i, j, unused and h, invoke ih j with the smaller bound.
    let tail = tm!(st, [fun nat [fun [(c::terms::shift(st, goal, 1)) {0}]
        [fun (bound(st, s4, s1))
            [{4} {2} ["Nat.le_of_succ_le_succ'" ["Nat.succ" {2}]
                ["List.length" @[u] e (copies(st, i5))] {0}]]]]]);
    let step = tm!(st, [fun nat [fun [motive {0}] [fun nat
        ["Nat.rec" @[0] goal head tail {0}]]]]);
    let proof = tm!(st, ["Nat.rec" @[0] motive empty step n i h]);
    Some((x, At { ty: e, level: u }, proof))
}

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
pub(super) fn array_length(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<(Tm, Tm)> {
    let (head, levels, args) = spine(st, t)?;
    let [m, xs] = args[..] else {
        return None;
    };
    let direct = head == "List.length";
    let is_length = |st: &mut Store, v| {
        let len = tm!(st, ["List.length" @[v] m xs]);
        super::search::same(kern, st, l, t, len)
    };
    if let Some([e, n, x]) = list_of_array(st, xs) {
        return (m == e && is_length(st, 1)).then(|| (n, snd(st, e, n, x)));
    }
    if direct {
        let [u] = levels[..] else { return None };
        if let Some(known) = written_length(st, At { ty: m, level: u }, xs) {
            return Some(known);
        }
        // Transport an index bound along the length theorem even when the
        // original length is unknown.
        let list = args_of(st, xs, "PSigma.fst")
            .and_then(|[_, _, pair]| args_of(st, pair, "PSigma.mk"))
            .map_or(xs, |[_, _, list, _]| list);
        if let Some([e, old, i, f]) = args_of(st, list, "List.modify")
            && e == m
        {
            let h = tm!(st, ["List.length_modify" @[u] m old i f]);
            return Some((tm!(st, ["List.length" @[u] m old]), h));
        }
        if let Some([e, old, lo, hi, part]) = args_of(st, list, "List.splice")
            && e == m
        {
            let written = tm!(st, ["List.take" @[u] m ["Nat.sub" hi lo] part]);
            let h = tm!(st, ["List.length_overwrite" @[u] m written old lo]);
            return Some((tm!(st, ["List.length" @[u] m old]), h));
        }
    }
    // `map f (list of x)`
    let [e, _, _, cons, inner] = args_of(st, xs, "List.rec")?;
    let (_, levels, _) = spine(st, xs)?;
    let [u, v] = levels[..] else { return None };
    let f = mapped_fn(st, cons)?;
    if k::list_map_at(st, [u, v], e, m, f, inner) != xs || !is_length(st, v) {
        return None;
    }
    // len M (map f l) = len E l
    let kept = map_keeps_length(st, [u, v], e, m, f);
    let kept = mk::app(st, kept, inner);
    let inner_len = tm!(st, ["List.length" @[u] e inner]);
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

/// The list of the array `[x; n]`, in every list that [`written_length`]
/// knows the length of.
const WRITTEN: &str = "List.replicate";

/// `len(M, list) = n` with its proof, where `list` is `[x; n]` written out,
/// after any writes to its elements and any ranges taken of it: `n` is a
/// numeral. The kernel would count the elements to find it.
fn written_length(st: &mut Store, elem: At, list: Tm) -> Option<(Tm, Tm)> {
    let At { ty: m, level: u } = elem;
    let nat = konst(st, "Nat");
    let (head, _, args) = spine(st, list)?;
    let (head, args) = (head.to_owned(), args);
    // `len(M, list) = v`, from `h : len(M, list) = t` and `e : t = v`
    let through = |st: &mut Store, t: Tm, h: Tm, (v, e): (Tm, Tm)| {
        let len = tm!(st, ["List.length" @[u] m list]);
        let body = tm!(st, ["Eq" @[1] nat len {1}]);
        (v, Along::new(nat, t, v, e).forward(st, body, h))
    };
    match (head.as_str(), &args[..]) {
        ("PSigma.fst", &[_, _, pair]) => {
            let [_, _, list, _] = args_of(st, pair, "PSigma.mk")?;
            written_length(st, elem, list)
        }
        (WRITTEN, &[_, n, x]) => {
            let v = index_numeral(st, n)?;
            let v = mk::nat(st, v);
            Some((v, tm!(st, ["List.length_replicate" @[u] m n x])))
        }
        ("List.modify", &[_, old, i, f]) => {
            let known = written_length(st, elem, old)?;
            let h = tm!(st, ["List.length_modify" @[u] m old i f]);
            let old = tm!(st, ["List.length" @[u] m old]);
            Some(through(st, old, h, known))
        }
        ("List.splice", &[_, old, lo, hi, part]) => {
            let (n, h) = written_length(st, elem, old)?;
            let is_n = tm!(st, [fun nat ["Eq" @[1] nat {0} n]]);
            Some((
                n,
                tm!(st, ["List.splice_keeps" @[u] m is_n old lo hi part h]),
            ))
        }
        ("List.take", &[_, hi, of]) => {
            let (_, le) = within(st, elem, hi, of)?;
            let v = index_numeral(st, hi)?;
            Some((
                mk::nat(st, v),
                tm!(st, ["List.length_take" @[u] m of hi le]),
            ))
        }
        ("List.drop", &[_, lo, of]) => {
            let ((n, e), le) = within(st, elem, lo, of)?;
            // `len(M, list) + lo = len(M, of)`
            let h = tm!(st, ["List.length_drop" @[u] m lo of le]);
            let (old, len) = (
                tm!(st, ["List.length" @[u] m of]),
                tm!(st, ["List.length" @[u] m list]),
            );
            let sum = tm!(st, ["Nat.add" len lo]);
            let body = tm!(st, ["Eq" @[1] nat sum {1}]);
            let h = Along::new(nat, old, n, e).forward(st, body, h);
            // `x + lo = n` gives `x = n - lo`, for any `x`: at this one the
            // kernel would count to compare them
            let left = index_numeral(st, n)? - index_numeral(st, lo)?;
            let v = mk::nat(st, left);
            let names = ["$length".to_owned(), "$sum".to_owned()];
            let [x, sum_is_n] = [0, 1].map(|i: usize| mk::var(st, &names[i]));
            let sum = tm!(st, ["Nat.add" x lo]);
            let body = tm!(st, ["Eq" @[1] nat x ["Nat.sub" {1} lo]]);
            let refl = tm!(st, ["Eq.refl" @[1] nat x]);
            let less = Along::new(nat, sum, n, sum_is_n).forward(st, body, refl);
            let less = under(st, less, &names)?;
            let less = tm!(st, [fun nat [fun ["Eq" @[1] nat ["Nat.add" {0} lo] n] less]]);
            Some((v, tm!(st, [less len h])))
        }
        _ => None,
    }
}

/// `at <= len(M, list)` for the numeral `at` of a range's end, where the
/// length of `list` is known: that length, and the proof.
fn within(st: &mut Store, elem: At, at: Tm, list: Tm) -> Option<((Tm, Tm), Tm)> {
    let At { ty: m, level: u } = elem;
    let (n, e) = written_length(st, elem, list)?;
    if index_numeral(st, at)? > index_numeral(st, n)? {
        return None;
    }
    let (nat, yes) = (konst(st, "Nat"), super::search::decided_as(st, true));
    let le = tm!(st, ["Nat.ble.sound" at n yes]);
    let body = tm!(st, ["Nat.le" at {1}]);
    let len = tm!(st, ["List.length" @[u] m list]);
    let le = Along::new(nat, len, n, e).transport(st, body, le);
    Some(((n, e), le))
}

/// The numeral that an index written out is, itself or as the value of its
/// snapshot.
pub(super) fn index_numeral(st: &Store, t: Tm) -> Option<u128> {
    let t = args_of(st, t, "PSigma.fst")
        .and_then(|[_, _, pair]| args_of(st, pair, "PSigma.mk"))
        .map_or(t, |[_, _, n, _]| n);
    match st.tm_view(t) {
        View::Nat { n } => st.digits(n).parse().ok(),
        _ => None,
    }
}

/// The function [`k::list_map`] applies to each element, from its `cons`
/// case `fun x r ih => cons M (f x) ih`.
fn mapped_fn(st: &mut Store, cons: Tm) -> Option<Tm> {
    let mut body = cons;
    for _ in 0..3 {
        let View::Lam { body: inner, .. } = st.tm_view(body) else {
            return None;
        };
        body = inner;
    }
    let [_, fx, _] = args_of(st, body, "List.Cons")?;
    let (f, x) = split_last(st, fx)?;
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
fn map_keeps_length(st: &mut Store, [u, v]: [u32; 2], e: Tm, m: Tm, f: Tm) -> Tm {
    let (nat, one, list) = (konst(st, "Nat"), mk::nat(st, 1), tm!(st, ["List" @[u] e]));
    // `len M (map f xs)` and `len E xs` at `xs` bound `i` binders out
    let lengths = |st: &mut Store, i: u32| {
        let xs = mk::bound(st, i);
        let mapped = k::list_map_at(st, [u, v], e, m, f, xs);
        (
            tm!(st, ["List.length" @[v] m mapped]),
            tm!(st, ["List.length" @[u] e xs]),
        )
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
    tm!(st, [fun list ["List.rec" @[u, 0] e
        [fun list claim]
        ["Eq.refl" @[1] nat zero]
        [fun e [fun list [fun claim cons_case]]]
        {0}]])
}

/// A goal with each `len(model(b))` of an array `b` replaced by its length.
pub(super) struct AtLengths {
    pub goal: Tm,
    /// Each equation used, with what it was used in, abstracted over it.
    moved: Vec<(Along, Tm)>,
}

impl AtLengths {
    /// [`Self::of`] a goal without variables, whose arrays are written out.
    pub fn of_closed(
        kern: &k::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        goal: Tm,
    ) -> Option<AtLengths> {
        let written = konst(st, WRITTEN);
        if Sought::new(st, written).is_not_in(st, goal.0) {
            return None;
        }
        Self::of(kern, st, l, goal)
    }

    /// `None` where `goal` has no such length.
    pub fn of(
        kern: &k::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        goal: Tm,
    ) -> Option<AtLengths> {
        let mut moved: Vec<(Along, Tm)> = vec![];
        let mut at = goal;
        // the lengths that `put` leaves
        let mut kept: Vec<Tm> = vec![];
        while let Some(e) = find(kern, st, l, at, &kept) {
            let next = put(st, at, e.t, |_, _| e.v);
            if next == at || occurs(st, e.t, next) {
                kept.push(e.t);
            }
            if next != at {
                moved.push((e, put(st, at, e.t, |st, under| mk::bound(st, 1 + under))));
                at = next;
            }
        }
        (!moved.is_empty()).then_some(AtLengths { goal: at, moved })
    }

    /// The proof of the goal as it was, from the proof `p` of [`Self::goal`].
    pub fn back(self, st: &mut Store, p: Tm) -> Tm {
        self.moved
            .into_iter()
            .rev()
            .fold(p, |p, (e, body)| e.transport(st, body, p))
    }
}

/// `t` with `target` replaced where [`parts`] finds it, given the binders of
/// `t` it is under. The condition of `forall j, j < len(xs) ==> P(xs[j])`
/// stays: it is the proof that `xs[j]` holds, which must be about `len(xs)`.
fn put(st: &mut Store, t: Tm, target: Tm, by: impl Fn(&mut Store, u32) -> Tm) -> Tm {
    fn go(
        st: &mut Store,
        t: Tm,
        (target, sought): (Tm, &Sought),
        by: &dyn Fn(&mut Store, u32) -> Tm,
        over: u32,
    ) -> Tm {
        replace(
            st,
            t,
            &|st, id| sought.is_not_in(st, id),
            &mut |st, u, under| {
                let under = over + under;
                if u == target {
                    return Some(by(st, under));
                }
                if fixes_its_parts(st, u) {
                    return Some(u);
                }
                let (domain, body, pi) = match st.tm_view(u) {
                    View::Pi { domain, body } => (domain, body, true),
                    View::Lam { domain, body } => (domain, body, false),
                    _ => return None,
                };
                if sought.is_not_in(st, domain.0) || !held_in(st, body) {
                    return None;
                }
                let body = go(st, body, (target, sought), by, under + 1);
                Some(match pi {
                    true => mk::pi(st, domain, body),
                    false => mk::lam(st, domain, body),
                })
            },
        )
    }
    let sought = Sought::new(st, target);
    go(st, t, (target, &sought), &by, 0)
}

/// Whether a term in `body` that [`fixes_its_parts`] names the binder that
/// `body` is directly under.
fn held_in(st: &mut Store, body: Tm) -> bool {
    let closed = |st: &Store, id: Id| st.info(id).closed();
    let mut held = false;
    replace(st, body, &closed, &mut |st, u, under| {
        if !fixes_its_parts(st, u) {
            return None;
        }
        replace(st, u, &closed, &mut |st, v, inside| {
            held |= matches!(st.tm_view(v), View::Bound { i } if i == under + inside);
            None
        });
        Some(u)
    });
    held
}

/// The parts of `t` in which a length may be replaced.
fn parts(st: &Store, t: Tm) -> TmIds {
    match st.tm_view(t) {
        View::LetE { ty, value, body } => TmIds::from_slice(&[ty, value, body]),
        _ if fixes_its_parts(st, t) => TmIds::new(),
        _ => plain_parts(st, t),
    }
}

/// Whether `t` holds a proof about its other parts: an element's index with
/// the proof that it is in range, a snapshot's value with the proof of its
/// range. With a part replaced, that proof would be of something else.
fn fixes_its_parts(st: &Store, t: Tm) -> bool {
    matches!(head_const(st, t), Some("List.get" | "PSigma.mk"))
}

/// The first `len(..)` of an array's contents in `t` with no loose binder
/// that is not among `kept`, with its length.
fn find(
    kern: &k::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
    kept: &[Tm],
) -> Option<Along> {
    // a length is a constant applied to an element type and a list
    let mut lengths = vec![];
    each(st, t, parts, &mut |t| {
        if arity(st, t) >= 2
            && head_const(st, t).is_some()
            && !has_loose(st, t)
            && !kept.contains(&t)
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

/// `t = v` for each length in `ts` that [`written_length`] knows, outside the
/// proofs in them: `t` is the length, or the snapshot of an integer that has
/// it as its value, and `v` the same of a numeral.
fn known_lengths(st: &mut Store, ts: &[Tm]) -> Vec<Along> {
    fn length(st: &Store, t: Tm) -> Option<[Tm; 2]> {
        args_of(st, t, "List.length").filter(|_| !has_loose(st, t))
    }
    // what a term must hold to have such a length in it
    let needs = [WRITTEN, "List.length"].map(|c| {
        let c = konst(st, c);
        Sought::new(st, c)
    });
    fn go(st: &Store, id: Id, needs: &[Sought; 2], seen: &mut FxMap<Id, ()>, out: &mut Vec<Tm>) {
        if needs.iter().any(|c| c.is_not_in(st, id)) || seen.insert(id, ()).is_some() {
            return;
        }
        if c::terms::is_tm(st, id) {
            let t = Tm::from(id);
            let known = match head_const(st, t) {
                Some("List.length") => length(st, t).is_some(),
                Some("PSigma.mk") => {
                    let value = args_of(st, t, "PSigma.mk").map(|[_, _, n, _]| n);
                    value.is_some_and(|n| length(st, n).is_some()) && !has_loose(st, t)
                }
                _ => false,
            };
            if known {
                out.push(t);
                return;
            }
            if fixes_its_parts(st, t) {
                return;
            }
        }
        st.children(id, &mut |c| go(st, c, needs, seen, out));
    }
    let (mut seen, mut found) = (FxMap::default(), vec![]);
    for t in ts {
        go(st, t.0, &needs, &mut seen, &mut found);
    }
    let nat = konst(st, "Nat");
    let mut out = vec![];
    for t in found {
        let snapshot = args_of(st, t, "PSigma.mk");
        let len = snapshot.map_or(t, |[_, _, n, _]| n);
        let Some([m, xs]) = length(st, len) else {
            continue;
        };
        let Some((_, levels, _)) = spine(st, len) else {
            continue;
        };
        let [level] = levels[..] else { continue };
        let Some((n, h)) = written_length(st, At { ty: m, level }, xs) else {
            continue;
        };
        let e = Along::new(nat, len, n, h);
        out.push(match snapshot {
            Some([_, fits, _, f]) => of_snapshots(st, e, fits, f),
            None => e,
        });
    }
    out
}

/// `(n, f) = (v, _)`, two snapshots of an integer type whose range is `fits`,
/// from `e : n = v`: any two proofs of the range are one.
fn of_snapshots(st: &mut Store, e: Along, fits: Tm, f: Tm) -> Along {
    let (nat, n) = (e.ty, e.t);
    let ty = tm!(st, ["PSigma" @[1, 0] nat fits]);
    let t = tm!(st, ["PSigma.mk" @[1, 0] nat fits n f]);
    let there = {
        let body = tm!(st, [fits {1}]);
        e.forward(st, body, f)
    };
    let body = tm!(st, [pi [fits {1}] ["Eq" @[1] ty t ["PSigma.mk" @[1, 0] nat fits {2} {0}]]]);
    let refl = tm!(st, [fun [fits n] ["Eq.refl" @[1] ty t]]);
    let h = e.forward(st, body, refl);
    let v = tm!(st, ["PSigma.mk" @[1, 0] nat fits (e.v) there]);
    Along::new(ty, t, v, tm!(st, [h there]))
}

/// A scope and a goal in which each length that [`written_length`] knows is
/// its numeral.
pub(super) struct Measured {
    pub scope: Vec<(String, c::LogicalTy)>,
    pub goal: Tm,
    back: Vec<(Along, Tm)>,
    /// Each fact restated, with its proof.
    facts: Vec<(String, Tm, Tm)>,
}

impl Measured {
    /// `None` where the scope `l` and `goal` have no such length.
    pub fn of(
        kern: &k::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        goal: Tm,
    ) -> Option<Measured> {
        let written = konst(st, WRITTEN);
        let written = Sought::new(st, written);
        let mut read = vec![];
        let mut note = |st: &Store, t: Tm| {
            if !written.is_not_in(st, t.0) {
                read.push(t);
            }
        };
        note(st, goal);
        for (_, a) in l {
            if let Some(t) = super::search::prop_of(a) {
                note(st, t);
            }
            if let c::LogicalTy::Defined { value, .. } = a {
                note(st, *value);
            }
        }
        if read.is_empty() {
            return None;
        }
        let known = known_lengths(st, &read);
        if known.is_empty() {
            return None;
        }
        // A variable whose value has such a length is read as that value.
        let mut defs: Vec<(String, Tm)> = vec![];
        for (x, a) in l {
            if let c::LogicalTy::Defined { value, .. } = a
                && let value = value.subst(st, &defs)
                && known.iter().any(|e| occurs(st, e.t, value))
            {
                // not a proof, which no step looks into
                if !matches!(kern.type_of(st, l, &value), Some((_, 0))) {
                    defs.push((x.clone(), value));
                }
            }
        }
        // `t` with each length replaced, and the way there
        let read = |st: &mut Store, t: Tm| {
            let (mut t, mut moved) = (t.subst(st, &defs), vec![]);
            for &e in &known {
                let at = put(st, t, e.t, |_, _| e.v);
                if at != t {
                    moved.push((e, put(st, t, e.t, |st, under| mk::bound(st, 1 + under))));
                    t = at;
                }
            }
            (t, moved)
        };
        let (mut scope, mut facts) = (Vec::with_capacity(l.len()), vec![]);
        for (x, a) in l {
            if let Some(t) = super::search::prop_of(a)
                && let (at, moved) = read(st, t)
                && !moved.is_empty()
            {
                // the fact as it was stays for what names it, but the search
                // does not read it
                let s = st.shape(ShapeView::Proof { prop: t });
                scope.push((x.clone(), c::LogicalTy::Snap { s }));
                let h = mk::var(st, x);
                let h = moved
                    .into_iter()
                    .fold(h, |h, (e, body)| e.forward(st, body, h));
                let x = format!("{x}$measured");
                scope.push((x.clone(), super::search::prop(at)));
                facts.push((x, at, h));
            } else {
                scope.push((x.clone(), a.clone()));
            }
        }
        let (goal, back) = read(st, goal);
        Some(Measured {
            scope,
            goal,
            back,
            facts,
        })
    }

    /// The proof of the goal as it was, from the proof `p` of [`Self::goal`]
    /// in [`Self::scope`].
    pub fn restore(self, st: &mut Store, p: Tm) -> Option<Tm> {
        let p = self
            .back
            .into_iter()
            .rev()
            .fold(p, |p, (e, body)| e.transport(st, body, p));
        lets(st, p, &self.facts)
    }
}
