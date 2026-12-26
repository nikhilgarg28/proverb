//! A certificate with each atom, each numeral written as a term, and each
//! `Int` they split, written once: a `let` of it over the proof, which names
//! it everywhere else. Every row and lemma restates its terms, so without
//! this a certificate repeats each of them once per mention.
//!
//! A numeral is not named inside an atom. It is small, and an atom's types
//! can mention it (a field of a struct names the struct's whole type): the
//! atom would then have a type spelled in another way than the facts about
//! it have, and the kernel would compare the two part by part.

use super::{Atoms, spine};
use proverb_core::chapter13::Tm;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store};

/// `body` with the terms of `atoms` it mentions written once.
pub(super) fn share(st: &mut Store, body: Tm, atoms: &Atoms) -> Option<Tm> {
    let candidates = candidates(st, atoms);
    share_terms(st, body, &candidates)
}

/// A term to share.
#[derive(Clone, Copy)]
pub(super) struct Shared {
    term: Tm,
    ty: Tm,
    /// Named also where it stands inside another shared term.
    nested: bool,
}

impl Shared {
    pub(super) fn atom(term: Tm, ty: Tm) -> Self {
        Self {
            term,
            ty,
            nested: true,
        }
    }
}

/// The terms to share.
fn candidates(st: &mut Store, atoms: &Atoms) -> Vec<Shared> {
    let (nat, int) = (mk::c(st, "Nat", &[]), mk::c(st, "Int", &[]));
    let mut shared: Vec<Shared> = vec![];
    let mut note = |x: Shared| {
        if !trivial(st, x.term) && !shared.iter().any(|s| s.term == x.term) {
            shared.push(x);
        }
    };
    for t in &atoms.terms {
        if let Some(("Lin.ipos" | "Lin.ineg", args)) = spine(st, *t)
            && let [x] = args[..]
        {
            note(Shared::atom(x, int));
        }
        note(Shared::atom(*t, nat));
    }
    for t in &atoms.numerals {
        note(Shared {
            term: *t,
            ty: nat,
            nested: false,
        });
    }
    shared
}

/// A term no larger than its name would be.
pub(super) fn trivial(st: &Store, t: Tm) -> bool {
    matches!(
        st.tm_view(t),
        View::Var { .. } | View::Bound { .. } | View::Nat { .. } | View::Const { .. }
    )
}

/// `body` under a `let` of each of `shared` it mentions. A containing term
/// is bound closer to the body, so its definition can refer to the parts it
/// shares with other terms. None where `body` has a capture, which nothing
/// can bind.
pub(super) fn share_terms(st: &mut Store, body: Tm, shared: &[Shared]) -> Option<Tm> {
    if shared.is_empty() {
        return Some(body);
    }
    if st.info(body.0).has_now() {
        return None;
    }
    let mut parts = Parts::of(shared, |_| true);
    // Those named inside another shared term.
    let mut nested = Parts::of(shared, |s| s.nested);
    let inside = nested.inside(st, shared);
    // An occurrence inside a larger match will move into its let value.
    // Include those occurrences when deciding which terms to keep.
    let mut used = vec![false; shared.len()];
    for i in parts.outermost(st, body.0) {
        used[i] = true;
        for (used, inside) in used.iter_mut().zip(&inside[i]) {
            *used |= inside;
        }
    }
    let order = share_order(&inside, &used);
    let mut place = vec![None; shared.len()];
    for (p, i) in (0..).zip(&order) {
        place[*i] = Some(p);
    }
    let mut out = parts.bind(st, body, &place, 0);
    for (p, i) in (0..).zip(&order) {
        let value = nested.bind(st, shared[*i].term, &place, p + 1);
        out = mk::let_e(st, shared[*i].ty, value, out);
    }
    Some(out)
}

/// The terms in use, each before those inside it. Keep the established
/// order, including swap_remove's tie break. `inside[i][j]` says that the
/// term `j` is a part of the term `i`.
fn share_order(inside: &[Vec<bool>], used: &[bool]) -> Vec<usize> {
    let mut left: Vec<usize> = (0..used.len()).collect();
    let mut order = Vec::with_capacity(left.len());
    while !left.is_empty() {
        let at = left
            .iter()
            .position(|i| !left.iter().any(|j| inside[*j][*i]))
            .unwrap_or(0);
        let i = left.swap_remove(at);
        if used[i] {
            order.push(i);
        }
    }
    order
}

/// Where the shared terms occur.
struct Parts {
    /// Each shared term's place in the list of them.
    index: FxMap<Id, usize>,
    /// The nodes met that have no shared term in them.
    without: FxMap<Id, ()>,
}

impl Parts {
    fn of(shared: &[Shared], keep: impl Fn(&Shared) -> bool) -> Self {
        Self {
            index: (shared.iter().enumerate())
                .filter(|(_, s)| keep(s))
                .map(|(i, s)| (s.term.0, i))
                .collect(),
            without: FxMap::default(),
        }
    }

    /// The shared terms in `t` that are in no other in it, each once.
    fn outermost(&mut self, st: &Store, t: Id) -> Vec<usize> {
        let (mut found, mut seen) = (vec![], FxMap::default());
        self.walk(st, t, &mut seen, &mut found);
        found
    }

    /// Whether `t` has a shared term in it. `seen` holds those walked that do.
    fn walk(
        &mut self,
        st: &Store,
        t: Id,
        seen: &mut FxMap<Id, ()>,
        found: &mut Vec<usize>,
    ) -> bool {
        if self.without.contains_key(&t) {
            return false;
        }
        if seen.contains_key(&t) {
            return true;
        }
        let mut any = false;
        if let Some(&i) = self.index.get(&t) {
            found.push(i);
            any = true;
        } else {
            st.children(t, &mut |c| any |= self.walk(st, c, seen, found));
        }
        if any {
            seen.insert(t, ());
        } else {
            self.without.insert(t, ());
        }
        any
    }

    /// For each shared term, which others are parts of it, at any depth.
    fn inside(&mut self, st: &Store, shared: &[Shared]) -> Vec<Vec<bool>> {
        // Those directly inside each. A part's id is below the id of a term
        // that has it, so in the order of ids each term's parts come first.
        let mut order: Vec<usize> = (0..shared.len()).collect();
        order.sort_by_key(|i| shared[*i].term);
        let mut inside = vec![vec![false; shared.len()]; shared.len()];
        for i in order {
            let mut parts = vec![];
            st.children(shared[i].term.0, &mut |c| {
                parts.extend(self.outermost(st, c))
            });
            let mut row = vec![false; shared.len()];
            for j in parts {
                row[j] = true;
                for (row, inside) in row.iter_mut().zip(&inside[j]) {
                    *row |= inside;
                }
            }
            inside[i] = row;
        }
        inside
    }

    /// `t` with each shared term placed at `from` or later as its binder,
    /// the one at `from` the innermost outside `t`.
    fn bind(&self, st: &mut Store, t: Tm, place: &[Option<u32>], from: u32) -> Tm {
        let mut done = FxMap::default();
        Tm::from(self.bind_in(st, t.0, place, from, 0, &mut done))
    }

    fn bind_in(
        &self,
        st: &mut Store,
        t: Id,
        place: &[Option<u32>],
        from: u32,
        depth: u32,
        done: &mut FxMap<(Id, u32), Id>,
    ) -> Id {
        if self.without.contains_key(&t) {
            return t;
        }
        if let Some(&i) = self.index.get(&t)
            && let Some(p) = place[i].and_then(|p| p.checked_sub(from))
        {
            return st.bound(depth + p);
        }
        if let Some(&r) = done.get(&(t, depth)) {
            return r;
        }
        let r = st.map_children(t, &mut |st, c, under| {
            self.bind_in(st, c, place, from, depth + under, done)
        });
        done.insert((t, depth), r);
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_core::chapter13::tree::{app, bound, c, id, lam, var};
    use proverb_core::chapter13::{TmTree, new_store};
    use std::sync::Arc;

    #[test]
    fn nested_shared_terms_are_bound_in_their_definitions() {
        let nat = || c("Nat", &[]);
        let let_e = |value, body| TmTree::LetE {
            ty: Arc::new(nat()),
            value: Arc::new(value),
            body: Arc::new(body),
        };
        let inner = app(var("f"), var("x"));
        let outer = app(var("g"), inner.clone());
        let unused = app(var("h"), var("y"));
        let body = lam(outer.clone(), app(outer.clone(), inner.clone()));
        let expected = let_e(
            inner.clone(),
            let_e(
                app(var("g"), bound(0)),
                lam(bound(0), app(bound(1), bound(2))),
            ),
        );
        let st = &mut new_store();
        let nat = id(st, &nat());
        let shared = [inner, unused, outer].map(|t| Shared::atom(id(st, &t), nat));
        let body = id(st, &body);
        let expected = id(st, &expected);
        assert_eq!(share_terms(st, body, &shared), Some(expected));
    }

    #[test]
    fn a_numeral_keeps_its_place_inside_an_atom() {
        let nat = || c("Nat", &[]);
        let let_e = |value, body| TmTree::LetE {
            ty: Arc::new(nat()),
            value: Arc::new(value),
            body: Arc::new(body),
        };
        let one = app(c("Nat.succ", &[]), c("Nat.zero", &[]));
        let atom = app(var("f"), one.clone());
        let body = app(app(var("le"), one.clone()), atom.clone());
        let expected = let_e(
            one.clone(),
            let_e(atom.clone(), app(app(var("le"), bound(1)), bound(0))),
        );
        let st = &mut new_store();
        let nat = id(st, &nat());
        let numeral = Shared {
            term: id(st, &one),
            ty: nat,
            nested: false,
        };
        let shared = [Shared::atom(id(st, &atom), nat), numeral];
        let body = id(st, &body);
        let expected = id(st, &expected);
        assert_eq!(share_terms(st, body, &shared), Some(expected));
    }
}
