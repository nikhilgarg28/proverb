//! The proof search that stands in for holes.
//!
//! The search is that of `provable` in `lean/Proverb/Syntax.lean`: a goal
//! holds if, after rewriting three times with the known equalities and
//! evaluating, it is `true`, or is a known fact so rewritten, or is `t != 0`
//! where a fact `n < t` is known; inequality from a negated equality, either
//! way round, or from a known `y != x`; `a <= b` from a known `a < b`; or if
//! the goal as written is a known fact; or, last, if the procedure `linear`
//! proves it from the facts so rewritten (`crate::linear`).
//!
//! Done as written, each obligation rewrites every known fact with every
//! known equality. This module gives the same answers while doing work in
//! proportion to what changed:
//!
//! * A rewriting pass applies the equalities in order, and an equality
//!   whose left side does not occur in the term changes nothing. So a pass
//!   looks up which equalities have a left side occurring in the term and
//!   applies only those, in order.
//! * The rewritten form of each fact is kept. Adding an equality `l = r`
//!   at the end changes the form of a fact only if `l` occurs in one of the
//!   three terms its passes produced, so those are indexed by subterm and
//!   only the facts found under `l` are rewritten again.
//! * Every change is recorded, so the state can be taken back to any
//!   earlier list of facts. A branch of the program has the facts of the
//!   state it started from followed by its own, so moving between branches
//!   undoes and redoes only what the branches do not share.
//!
//! This is scaffolding in the same sense the search is: when proofs arrive
//! as terms from the elaborator, the checker will check them and not search.

use crate::intern::{EQ, LE, LT, NE, NONE};
use crate::linear::linear;
use crate::store::{Node, Ops, Store, TermId};

enum Undo {
    /// A fact was added; `eq` if it was also added to the equalities.
    Fact { eq: bool },
    /// An entry was added to the occurrence list of this term.
    Occ(TermId),
    /// The form of a fact was replaced; these are the old values.
    Form { fact: u32, form: TermId, bound: u32 },
}

#[derive(Default)]
pub struct Search {
    /// The facts taken into account, in order.
    seen: Vec<TermId>,
    /// The equalities among them, in order, as left and right sides.
    eqs: Vec<(TermId, TermId)>,
    /// By term: the last equality with that left side.
    eq_last: Vec<u32>,
    /// By equality: the one before it with the same left side.
    eq_prev: Vec<u32>,
    /// By fact: its form after rewriting and evaluation.
    form: Vec<TermId>,
    /// By fact: `t`, if its form is `n < t` for a literal `n`.
    bound: Vec<u32>,
    /// By term: the last entry of `occ` for a fact whose passes mention it.
    occ_last: Vec<u32>,
    /// Entries: a fact, and the entry before it for the same term.
    occ: Vec<(u32, u32)>,
    trail: Vec<Undo>,
    affected: Vec<u32>,
}

fn slot(table: &mut Vec<u32>, t: TermId) -> &mut u32 {
    let i = t.0 as usize;
    if i >= table.len() {
        table.resize(i + 1, NONE);
    }
    &mut table[i]
}

fn at(table: &[u32], t: TermId) -> u32 {
    table.get(t.0 as usize).copied().unwrap_or(NONE)
}

impl Search {
    /// Start a function: its store is new, so nothing kept means anything.
    pub fn reset(&mut self) {
        self.seen.clear();
        self.eqs.clear();
        self.eq_last.clear();
        self.eq_prev.clear();
        self.form.clear();
        self.bound.clear();
        self.occ_last.clear();
        self.occ.clear();
        self.trail.clear();
    }

    /// Whether `p` follows from `facts`.
    pub fn provable(&mut self, st: &mut Store, ops: &Ops, facts: &[TermId], p: TermId) -> bool {
        self.sync(st, ops, facts);
        let q = self.norm(st, ops, p);
        if st.node(q) == Node::Bool(true) || facts.contains(&p) || self.form.contains(&q) {
            return true;
        }
        let direct = match st.as_binary(q) {
            Some((NE, x, y)) => {
                if st.node(y) == Node::Nat(0) && self.bound.contains(&x.0) {
                    return true;
                }
                let equal = st.mk2(EQ, x, y);
                let unequal = st.negated(equal);
                let flipped = st.mk2(EQ, y, x);
                let flipped = st.negated(flipped);
                let other = st.mk2(NE, y, x);
                self.form.contains(&unequal)
                    || self.form.contains(&flipped)
                    || self.form.contains(&other)
            }
            Some((LE, x, y)) => {
                let lt = st.mk2(LT, x, y);
                x == y || self.form.contains(&lt)
            }
            _ => false,
        };
        // last, and only for a goal nothing cheaper proves
        direct || linear(st, &self.form, q)
    }

    /// Make `seen` equal to `facts`.
    fn sync(&mut self, st: &mut Store, ops: &Ops, facts: &[TermId]) {
        let shared = self
            .seen
            .iter()
            .zip(facts)
            .take_while(|(a, b)| a == b)
            .count();
        while self.seen.len() > shared {
            self.undo_fact();
        }
        for &f in &facts[shared..] {
            self.add(st, ops, f);
        }
    }

    fn add(&mut self, st: &mut Store, ops: &Ops, f: TermId) {
        let eq = match st.as_binary(f) {
            Some((EQ, l, r))
                if !matches!(st.node(l), Node::Nat(_) | Node::BigNat(_) | Node::Bool(_)) =>
            {
                Some((l, r))
            }
            _ => None,
        };
        if let Some((l, r)) = eq {
            let last = slot(&mut self.eq_last, l);
            self.eq_prev.push(*last);
            *last = self.eqs.len() as u32;
            self.eqs.push((l, r));
            // the facts whose form the new equality can change
            self.affected.clear();
            let mut e = at(&self.occ_last, l);
            while e != NONE {
                let (fact, prev) = self.occ[e as usize];
                self.affected.push(fact);
                e = prev;
            }
            self.affected.sort_unstable();
            self.affected.dedup();
            for i in 0..self.affected.len() {
                let fact = self.affected[i];
                self.trail.push(Undo::Form {
                    fact,
                    form: self.form[fact as usize],
                    bound: self.bound[fact as usize],
                });
                self.reform(st, ops, fact);
            }
        }
        self.seen.push(f);
        self.form.push(f);
        self.bound.push(NONE);
        self.reform(st, ops, self.seen.len() as u32 - 1);
        self.trail.push(Undo::Fact { eq: eq.is_some() });
    }

    /// Take back the last fact and everything done because of it.
    fn undo_fact(&mut self) {
        let Some(Undo::Fact { eq }) = self.trail.pop() else {
            unreachable!("the trail ends with the record of the last fact");
        };
        self.seen.pop();
        self.form.pop();
        self.bound.pop();
        if eq {
            let (l, _) = self.eqs.pop().expect("an equality was recorded");
            self.eq_last[l.0 as usize] = self.eq_prev.pop().expect("with its predecessor");
        }
        while let Some(u) = self.trail.pop() {
            match u {
                Undo::Fact { .. } => {
                    self.trail.push(u);
                    break;
                }
                Undo::Occ(t) => {
                    let (_, prev) = self.occ.pop().expect("an occurrence was recorded");
                    self.occ_last[t.0 as usize] = prev;
                }
                Undo::Form { fact, form, bound } => {
                    self.form[fact as usize] = form;
                    self.bound[fact as usize] = bound;
                }
            }
        }
    }

    /// Compute the form of a fact from the equalities as they now stand, and
    /// index the terms its passes produce.
    fn reform(&mut self, st: &mut Store, ops: &Ops, fact: u32) {
        let f = self.seen[fact as usize];
        let t1 = self.rewrite(st, f);
        self.index(st, t1, fact);
        let t2 = self.rewrite(st, t1);
        let mut t3 = t2;
        // a pass that changes nothing changes nothing when repeated
        if t2 != t1 {
            self.index(st, t2, fact);
            t3 = self.rewrite(st, t2);
            if t3 != t2 {
                self.index(st, t3, fact);
            }
        }
        let n = st.eval(t3, ops);
        self.form[fact as usize] = n;
        self.bound[fact as usize] = match st.as_binary(n) {
            Some((LT, lo, t)) if st.is_nat(lo) => t.0,
            _ => NONE,
        };
    }

    /// Record that the passes of `fact` mention every subterm of `t` that
    /// could be the left side of an equality.
    fn index(&mut self, st: &Store, t: TermId, fact: u32) {
        match st.node(t) {
            Node::Nat(_) | Node::BigNat(_) | Node::Bool(_) => return,
            Node::App(f, x) => {
                self.index(st, f, fact);
                self.index(st, x, fact);
            }
            Node::Var(_) | Node::Const(_) | Node::Bytes(_) => {}
        }
        let last = slot(&mut self.occ_last, t);
        self.occ.push((fact, *last));
        *last = self.occ.len() as u32 - 1;
        self.trail.push(Undo::Occ(t));
    }

    /// The first equality at or after `from` whose left side occurs in `t`.
    fn first_eq(&self, st: &Store, t: TermId, from: u32) -> u32 {
        let mut best = NONE;
        // equalities with one left side are chained from the last backwards
        let mut e = at(&self.eq_last, t);
        while e != NONE && e >= from {
            best = e;
            e = self.eq_prev[e as usize];
        }
        if let Node::App(f, x) = st.node(t) {
            best = best
                .min(self.first_eq(st, f, from))
                .min(self.first_eq(st, x, from));
        }
        best
    }

    /// One pass: each equality in order, left to right.
    fn rewrite(&self, st: &mut Store, mut t: TermId) -> TermId {
        let mut from = 0;
        while (from as usize) < self.eqs.len() {
            let e = self.first_eq(st, t, from);
            if e == NONE {
                break;
            }
            let (l, r) = self.eqs[e as usize];
            t = st.replace(t, l, r);
            from = e + 1;
        }
        t
    }

    fn norm(&self, st: &mut Store, ops: &Ops, t: TermId) -> TermId {
        let t1 = self.rewrite(st, t);
        let t2 = self.rewrite(st, t1);
        let t3 = if t2 == t1 { t2 } else { self.rewrite(st, t2) };
        st.eval(t3, ops)
    }
}

/// The search on terms of the serialized form, outside any program:
/// whether it proves `goal` from `facts`, and whether `linear` taken alone
/// does. For comparison with the model.
pub fn answer(facts: &[crate::syntax::Term], goal: &crate::syntax::Term) -> (bool, bool) {
    let mut names = crate::intern::Names::default();
    let mut st = Store::default();
    let ops = Ops::default();
    let mut name = |s| names.intern(s);
    let facts: Vec<TermId> = facts.iter().map(|f| st.lower_term(f, &mut name)).collect();
    let goal = st.lower_term(goal, &mut name);
    let mut search = Search::default();
    let proved = search.provable(&mut st, &ops, &facts, goal);
    let q = search.norm(&mut st, &ops, goal);
    (proved, linear(&st, &search.form, q))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::{ADD, Names};

    /// The search as the model writes it: every fact rewritten with every
    /// equality at every question.
    fn slow(st: &mut Store, facts: &[TermId], p: TermId) -> bool {
        let ops = Ops::default();
        fn pass(st: &mut Store, facts: &[TermId], mut t: TermId) -> TermId {
            for &f in facts {
                if let Some((EQ, l, r)) = st.as_binary(f)
                    && !matches!(st.node(l), Node::Nat(_) | Node::BigNat(_) | Node::Bool(_))
                {
                    t = st.replace(t, l, r);
                }
            }
            t
        }
        fn norm(st: &mut Store, ops: &Ops, facts: &[TermId], t: TermId) -> TermId {
            let t = pass(st, facts, t);
            let t = pass(st, facts, t);
            let t = pass(st, facts, t);
            st.eval(t, ops)
        }
        let q = norm(st, &ops, facts, p);
        if st.node(q) == Node::Bool(true) || facts.contains(&p) {
            return true;
        }
        let known: Vec<TermId> = facts.iter().map(|&f| norm(st, &ops, facts, f)).collect();
        if known.contains(&q) {
            return true;
        }
        let direct = match st.as_binary(q) {
            Some((NE, x, y)) => {
                let a = st.mk2(EQ, x, y);
                let a = st.negated(a);
                let b = st.mk2(EQ, y, x);
                let b = st.negated(b);
                let c = st.mk2(NE, y, x);
                known.contains(&a)
                    || known.contains(&b)
                    || known.contains(&c)
                    || (st.node(y) == Node::Nat(0)
                        && known.iter().any(|&n| {
                            matches!(st.as_binary(n), Some((LT, lo, u)) if u == x && st.is_nat(lo))
                        }))
            }
            Some((LE, x, y)) => {
                let lt = st.mk2(LT, x, y);
                x == y || known.contains(&lt)
            }
            _ => false,
        };
        direct || linear(st, &known, q)
    }

    /// A small deterministic generator.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self, n: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (self.0 >> 33) % n
        }
    }

    fn term(st: &mut Store, rng: &mut Rng, vars: &[TermId], depth: u32) -> TermId {
        match rng.next(if depth == 0 { 2 } else { 4 }) {
            0 => vars[rng.next(vars.len() as u64) as usize],
            1 => st.nat(rng.next(4)),
            _ => {
                let op = [ADD, EQ, LT, NE, LE][rng.next(5) as usize];
                let a = term(st, rng, vars, depth - 1);
                let b = term(st, rng, vars, depth - 1);
                st.mk2(op, a, b)
            }
        }
    }

    /// Random facts and goals, with the list of facts growing, being cut
    /// back, and growing again as it does between the branches of a program.
    #[test]
    fn the_same_answers_as_the_search_as_written() {
        let mut names = Names::default();
        let mut st = Store::default();
        let vars: Vec<TermId> = ["a", "b", "c", "d"]
            .iter()
            .map(|v| {
                let n = names.intern(v);
                st.var(n)
            })
            .collect();
        let mut rng = Rng(7);
        let mut proved = 0;
        for round in 0..300 {
            let mut search = Search::default();
            let mut facts: Vec<TermId> = Vec::new();
            for step in 0..40 {
                match rng.next(10) {
                    0 | 1 => {
                        let keep = rng.next(facts.len() as u64 + 1) as usize;
                        facts.truncate(keep);
                    }
                    2..=4 => {
                        let l = term(&mut st, &mut rng, &vars, 1);
                        let r = term(&mut st, &mut rng, &vars, 2);
                        facts.push(st.mk2(EQ, l, r));
                    }
                    _ => {
                        let f = term(&mut st, &mut rng, &vars, 2);
                        facts.push(f);
                    }
                }
                let goal = term(&mut st, &mut rng, &vars, 2);
                let fast = search.provable(&mut st, &Ops::default(), &facts, goal);
                let want = slow(&mut st, &facts, goal);
                assert_eq!(fast, want, "round {round}, step {step}");
                proved += usize::from(want);
            }
        }
        assert!(
            proved > 500,
            "the test proves too little to mean much: {proved}"
        );
    }
}
