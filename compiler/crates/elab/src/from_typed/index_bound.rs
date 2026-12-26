//! The bound that `v[i]` asks for where the type of `v` implements `Index`
//! (`ops.index.bound`). It is a call of `in_bounds`, which a proof left to
//! find elsewhere would not open. Here nothing is left for the programmer to
//! name: the bound is that of the index, so its body is what has to hold.
//!
//! After a write `v[j] = x` the bound is about another value of `v`. What
//! `IndexMut` promises says how the two are related: every index but `j`
//! that was valid still is, and so is `j`.

use super::linear;
use super::search::{self, FactSearch, prop, prop_of};
use super::term::{Tm, bind_var, bool_eq, eq_parts, negation, pi, spine, tm};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::error::Why;
use proverb_core::chapter13::terms::{instantiate, mk};
use proverb_store::terms::Store;

/// How many writes back a bound is looked for.
const WRITES: usize = 64;

/// Before the names of the facts that a case of two indices adds.
const CASE: &str = "$index.case";

type Scope<'a> = &'a [(String, c::LogicalTy)];

/// The proof of the bound `want` for the hole `id`.
pub(super) fn prove(
    search: &FactSearch,
    id: u32,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: Scope<'_>,
    want: Tm,
) -> Result<Tm, Option<Why>> {
    // `A::bound(in_bounds(v, i))`, where the assurance is known
    let member = search::reduce_head(k, st, l, want).unwrap_or(want);
    let Some(valid) = search::unfold_predicate(k, st, l, member) else {
        return search.unasked(id, k, st, l, &prop(want));
    };
    if let Some(p) = opened(k, st, l, valid).or_else(|| kept(k, st, l, valid, WRITES)) {
        return Ok(p);
    }
    let body = search::unfold_predicate(k, st, l, valid);
    let found = search.unasked(id, k, st, l, &prop(body.unwrap_or(valid)));
    found.or_else(|why| search.unasked(id, k, st, l, &prop(want)).map_err(|_| why))
}

/// `valid`, a call of `in_bounds`, by the facts that arithmetic reads.
fn opened(k: &c::kernel::Kernel<'_>, st: &mut Store, l: Scope<'_>, valid: Tm) -> Option<Tm> {
    let body = search::unfold_predicate(k, st, l, valid)?;
    search::comparison(k, st, l, body, &mut None)
}

/// What `IndexMut::index_mut` gives of the indices it does not write:
/// `forall j, in_bounds(before, j) ==> !(j === i) ==> in_bounds(after, j)`.
struct Kept {
    proof: Tm,
    before: Tm,
    other: Tm,
    after: Tm,
}

impl Kept {
    /// The fact `proof : says` at the index `j`.
    fn at(st: &mut Store, proof: Tm, says: Tm, j: Tm) -> Option<Kept> {
        let (_, body) = pi(st, says)?;
        let body = instantiate(st, body, j);
        let (before, rest) = search::implication(st, body)?;
        let (other, after) = search::implication(st, rest)?;
        eq_parts(st, negation(st, other)?)?;
        let proof = mk::app(st, proof, j);
        Some(Kept {
            proof,
            before,
            other,
            after,
        })
    }
}

/// `valid` from the same bound before the last write, and so back over at
/// most `writes` of them.
fn kept(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: Scope<'_>,
    valid: Tm,
    writes: usize,
) -> Option<Tm> {
    let writes = writes.checked_sub(1)?;
    let (f, _, args) = spine(st, valid)?;
    let (f, j) = (f.to_owned(), *args.last()?);
    let write = l.iter().rev().find_map(|(x, a)| {
        let says = prop_of(a)?;
        let proof = mk::var(st, x);
        let write = Kept::at(st, proof, says, j)?;
        let of = |t| spine(st, t).is_some_and(|(g, _, _)| g == f);
        let related = of(write.before) && of(write.after);
        (related && search::same(k, st, l, write.after, valid)).then_some(write)
    })?;
    let before =
        (opened(k, st, l, write.before)).or_else(|| kept(k, st, l, write.before, writes))?;
    let proof = mk::app(st, write.proof, before);
    if let Ok(other) = linear::prove(k, st, l, write.other) {
        return Some(mk::app(st, proof, other));
    }
    // Nothing says whether it is the index written: it holds in both cases.
    let [_, a, b] = eq_parts(st, negation(st, write.other)?)?;
    let test = tm!(st, ["Nat.beq" a b]);
    let case = |st: &mut Store, value: bool| {
        let x = format!("{CASE}{}", l.len());
        let is = bool_eq(st, test, value);
        let h = mk::var(st, &x);
        let p = if value {
            let same = tm!(st, ["Eq" @[1] ["Nat"] a b]);
            let e = format!("{x}.same");
            let mut l = l.to_vec();
            l.push((e.clone(), prop(same)));
            let p = opened(k, st, &l, valid)?;
            let p = bind_var(st, p, &e)?;
            let p = mk::lam(st, same, p);
            tm!(st, [p ["Nat.beq.sound" a b h]])
        } else {
            tm!(st, [proof ["Nat.beq.refute" a b h]])
        };
        let p = bind_var(st, p, &x)?;
        Some(mk::lam(st, is, p))
    };
    let (no, yes) = (case(st, false)?, case(st, true)?);
    let motive = {
        let [test, valid] = [test, valid].map(|t| c::terms::shift(st, t, 1));
        let is = tm!(st, ["Eq" @[1] ["Bool"] test {0}]);
        let valid = c::terms::shift(st, valid, 1);
        let body = mk::pi(st, is, valid);
        let bool = tm!(st, ["Bool"]);
        mk::lam(st, bool, body)
    };
    let refl = tm!(st, ["Eq.refl" @[1] ["Bool"] test]);
    let proof = tm!(st, ["Bool.rec" @[0] motive no yes test refl]);
    search::has_type(k, st, l, proof, &prop(valid)).then_some(proof)
}
