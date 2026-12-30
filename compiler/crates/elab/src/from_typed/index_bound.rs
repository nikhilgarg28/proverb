//! The bound that `v[i]` asks for where the type of `v` implements `Index`
//! (`ops.index.bound`). It is a call of `in_bounds`, under the assurance
//! that the caller picked. Here nothing is left for the programmer to
//! name: `in_bounds` is `open`, so its body is what has to hold.
//!
//! After a write `v[j] = x` the bound is about another value of `v`. What
//! `IndexMut` promises says how the two are related: every index but `j`
//! that was valid still is, and so is `j`.

use super::search::{self, FactSearch, prop, prop_of};
use super::term::{Tm, bind_var, bool_eq, eq_parts, negation, pi, spine, tm};
use super::{linear, open_bodies};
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
    let scope = open_bodies::opened(k, st, l, &prop(valid));
    let bounds = Bounds {
        search,
        id,
        k,
        l,
        opened: scope.as_ref().map_or(l, |(scope, _)| scope),
    };
    if let Some(p) = (bounds.compare(st, valid, None)).or_else(|| bounds.kept(st, valid, WRITES)) {
        return Ok(p);
    }
    let found = search.unasked(id, k, st, l, &prop(valid));
    found.or_else(|why| search.unasked(id, k, st, l, &prop(want)).map_err(|_| why))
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

/// Where bounds are proved.
struct Bounds<'a, 'k> {
    search: &'a FactSearch,
    id: u32,
    k: &'a c::kernel::Kernel<'k>,
    l: Scope<'a>,
    /// `l`, with its calls of `open` fns opened.
    opened: Scope<'a>,
}

impl Bounds<'_, '_> {
    /// `valid`, a call of `in_bounds`, by the facts that arithmetic reads,
    /// `more` among them.
    fn compare(&self, st: &mut Store, valid: Tm, more: Option<(String, Tm)>) -> Option<Tm> {
        let body = open_bodies::opened(self.k, st, &[], &prop(valid))?.1;
        let body = prop_of(&body)?;
        let Some((x, fact)) = more else {
            return search::comparison(self.k, st, self.opened, body, &mut None);
        };
        let mut l = self.opened.to_vec();
        l.push((x, prop(fact)));
        search::comparison(self.k, st, &l, body, &mut None)
    }

    /// What the write that made the value in `valid` says of the index there.
    fn last_write(&self, st: &mut Store, valid: Tm) -> Option<Kept> {
        let (f, _, args) = spine(st, valid)?;
        let (f, j) = (f.to_owned(), *args.last()?);
        self.l.iter().rev().find_map(|(x, a)| {
            let says = prop_of(a)?;
            let proof = mk::var(st, x);
            let write = Kept::at(st, proof, says, j)?;
            let of = |t| spine(st, t).is_some_and(|(g, _, _)| g == f);
            let related = of(write.before) && of(write.after);
            (related && search::same(self.k, st, self.l, write.after, valid)).then_some(write)
        })
    }

    /// `valid` from the same bound before the last write, and so back over at
    /// most `writes` of them. Before the first of them, the bound is one that
    /// the search finds.
    fn kept(&self, st: &mut Store, valid: Tm, writes: usize) -> Option<Tm> {
        let (k, l) = (self.k, self.l);
        let writes = writes.checked_sub(1)?;
        let write = self.last_write(st, valid)?;
        let before = match self.compare(st, write.before, None) {
            Some(p) => p,
            None if self.last_write(st, write.before).is_some() => {
                self.kept(st, write.before, writes)?
            }
            None => {
                let found = (self.search).unasked(self.id, k, st, l, &prop(write.before));
                found.ok()?
            }
        };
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
                let p = self.compare(st, valid, Some((e.clone(), same)))?;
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
}
