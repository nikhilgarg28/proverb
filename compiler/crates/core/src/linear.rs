//! The procedure `linear` (logic.hole.linear).
//!
//! A goal follows from the facts if the facts and the goal's negation have
//! no solution in the integers. Sums, a product with a literal, and the
//! comparisons `lt`, `le`, `eq`, `ne` under `not` are read as linear
//! arithmetic; every other subterm is an atom, and the same term is the
//! same atom.
//!
//! This is `Lin.linear` of `lean/Proverb/Syntax.lean`, step for step: the
//! same atoms in the same order, the same rows in the same order, the same
//! limits tested at the same points. The two must give the same answer on
//! every input, including where a limit makes them give up, so a change to
//! either is a change to both. `cargo xtask diff-core` compares them.
//!
//! Numbers have no limit on their size, as in the model's `Int`. The
//! procedure first computes in `i128`, keeping every number within 2^62 so
//! that no step overflows (`num`). If a number would leave that range, it
//! solves the problem again from the start with integers of any size. The
//! steps are the same either way, so the answer is too.
//!
//! The procedure answers "proved" only when there is no solution. It is
//! not complete: it gives up past the limits below, it uses a case
//! distinction only where one side of it is ruled out, and over the
//! integers the elimination with rounding does not find every
//! contradiction.

mod num;

use crate::intern::{ADD, EQ, FxMap, LE, LT, MUL, NE, NOT, SUB};
use crate::store::{Node, Store, TermId};
use num::Number;
use num_bigint::BigInt;
use std::cmp::Ordering;

/// The most inequalities a system may have, before and after an atom is
/// eliminated.
const MAX_ROWS: usize = 256;

/// The most case distinctions considered.
const MAX_SPLITS: usize = 16;

/// A number left the range of `i128` computation; the problem is solved
/// again with integers of any size.
struct TooLarge;

/// `c + Σ k·atom`. The terms are in order of atom, with no zero
/// coefficient.
#[derive(Clone, PartialEq, Debug)]
struct Form<N> {
    c: N,
    ts: Vec<(u32, N)>,
}

impl<N: Number> Form<N> {
    fn constant(c: N) -> Self {
        Form { c, ts: Vec::new() }
    }

    fn atom(i: u32) -> Self {
        Form {
            c: N::zero(),
            ts: vec![(i, N::one())],
        }
    }

    fn scale(&self, k: &N) -> Self {
        if k.is_zero() {
            return Form::constant(N::zero());
        }
        Form {
            c: k.mul(&self.c),
            ts: self.ts.iter().map(|(i, a)| (*i, k.mul(a))).collect(),
        }
    }

    fn add(&self, g: &Self) -> Self {
        let mut ts = Vec::with_capacity(self.ts.len() + g.ts.len());
        let (mut x, mut y) = (0, 0);
        while x < self.ts.len() && y < g.ts.len() {
            let ((i, a), (j, b)) = (&self.ts[x], &g.ts[y]);
            if i < j {
                ts.push((*i, a.clone()));
                x += 1;
            } else if j < i {
                ts.push((*j, b.clone()));
                y += 1;
            } else {
                let s = a.add(b);
                if !s.is_zero() {
                    ts.push((*i, s));
                }
                x += 1;
                y += 1;
            }
        }
        ts.extend_from_slice(&self.ts[x..]);
        ts.extend_from_slice(&g.ts[y..]);
        Form {
            c: self.c.add(&g.c),
            ts,
        }
    }

    fn sub(&self, g: &Self) -> Self {
        self.add(&g.scale(&N::minus_one()))
    }

    fn coeff(&self, i: u32) -> N {
        self.ts
            .iter()
            .find(|(j, _)| *j == i)
            .map_or_else(N::zero, |(_, a)| a.clone())
    }

    /// The sign of the coefficient of atom `i`.
    fn sign(&self, i: u32) -> Ordering {
        self.ts
            .iter()
            .find(|(j, _)| *j == i)
            .map_or(Ordering::Equal, |(_, a)| a.sign())
    }

    fn without(&self, i: u32) -> Self {
        Form {
            c: self.c.clone(),
            ts: self.ts.iter().filter(|(j, _)| *j != i).cloned().collect(),
        }
    }

    fn within(&self) -> bool {
        self.c.within() && self.ts.iter().all(|(_, a)| a.within())
    }

    /// The greatest common divisor of the coefficients; 0 if there are none.
    fn gcd(&self) -> N {
        self.ts.iter().fold(N::zero(), |g, (_, a)| g.gcd(a))
    }

    /// The form with `sol` in place of atom `i`.
    fn subst(&self, i: u32, sol: &Self) -> Self {
        let a = self.coeff(i);
        if a.is_zero() {
            return self.clone();
        }
        self.without(i).add(&sol.scale(&a))
    }

    /// `f <= 0` over the integers, with the coefficients divided by their
    /// common divisor and the constant rounded up.
    fn tighten(&self) -> Self {
        let g = self.gcd();
        if g.is_zero() || g.is_unit() {
            return self.clone();
        }
        Form {
            c: self.c.neg().div_euclid(&g).neg(),
            ts: self.ts.iter().map(|(i, a)| (*i, a.div_exact(&g))).collect(),
        }
    }
}

fn checked<N: Number>(f: Form<N>) -> Result<Form<N>, TooLarge> {
    if f.within() { Ok(f) } else { Err(TooLarge) }
}

/// One side of a case distinction: forms equal to zero and forms at most
/// zero.
type Side<N> = (Vec<Form<N>>, Vec<Form<N>>);

/// What is assumed.
struct Problem<N> {
    /// The atoms met so far, by term.
    atoms: FxMap<TermId, u32>,
    /// For each atom that is a difference `a - b`: the atom and the forms
    /// of `a` and `b`.
    subs: Vec<(u32, Form<N>, Form<N>)>,
    /// Forms equal to zero.
    eqs: Vec<Form<N>>,
    /// Forms at most zero.
    les: Vec<Form<N>>,
    /// Forms other than zero.
    nes: Vec<Form<N>>,
    /// Propositions that are not arithmetic, with whether each holds.
    props: Vec<(TermId, bool)>,
}

impl<N: Number> Problem<N> {
    fn new() -> Self {
        Problem {
            atoms: FxMap::default(),
            subs: Vec::new(),
            eqs: Vec::new(),
            les: Vec::new(),
            nes: Vec::new(),
            props: Vec::new(),
        }
    }

    /// The atom of a term, and whether it is new.
    fn atom(&mut self, t: TermId) -> (u32, bool) {
        let next = self.atoms.len() as u32;
        match self.atoms.entry(t) {
            std::collections::hash_map::Entry::Occupied(e) => (*e.get(), false),
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(next);
                (next, true)
            }
        }
    }

    /// The linear form of a term. A literal is a constant; a sum is a sum;
    /// a product is linear if a side is a constant. A difference `a - b`
    /// is an atom of its own, since on the naturals it is `a - b` only
    /// where `b <= a`; that is recorded and used as a case distinction.
    /// Anything else is an atom.
    fn lin(&mut self, st: &Store, t: TermId) -> Result<Form<N>, TooLarge> {
        match st.node(t) {
            Node::Nat(n) => return checked(Form::constant(N::of_u64(n))),
            Node::BigNat(i) => {
                let n = N::of_big(st.big_nat_value(i)).ok_or(TooLarge)?;
                return checked(Form::constant(n));
            }
            _ => {}
        }
        if let Some((op, a, b)) = st.as_binary(t)
            && (op == ADD || op == MUL || op == SUB)
        {
            let fa = self.lin(st, a)?;
            let fb = self.lin(st, b)?;
            if op == ADD {
                return checked(fa.add(&fb));
            }
            if op == MUL && fa.ts.is_empty() {
                return checked(fb.scale(&fa.c));
            }
            if op == MUL && fb.ts.is_empty() {
                return checked(fa.scale(&fb.c));
            }
            let (i, new) = self.atom(t);
            if new && op == SUB {
                self.subs.push((i, fa, fb));
            }
            return Ok(Form::atom(i));
        }
        Ok(Form::atom(self.atom(t).0))
    }

    /// Assume a proposition, or with `pos` false, its negation.
    fn assume(&mut self, st: &Store, pos: bool, t: TermId) -> Result<(), TooLarge> {
        match st.node(t) {
            Node::Bool(b) => {
                if b != pos {
                    self.les.push(Form::constant(N::one()));
                }
                return Ok(());
            }
            Node::App(f, x) if st.node(f) == Node::Const(NOT) => {
                return self.assume(st, !pos, x);
            }
            _ => {}
        }
        let Some((op, a, b)) = st
            .as_binary(t)
            .filter(|&(op, ..)| matches!(op, LT | LE | EQ | NE))
        else {
            self.props.push((t, pos));
            return Ok(());
        };
        let fa = self.lin(st, a)?;
        let fb = self.lin(st, b)?;
        let d = checked(fa.sub(&fb))?;
        let one = Form::constant(N::one());
        if op == LT {
            let f = if pos {
                d.add(&one)
            } else {
                d.scale(&N::minus_one())
            };
            self.les.push(checked(f)?);
        } else if op == LE {
            let f = if pos { d } else { one.sub(&d) };
            self.les.push(checked(f)?);
        } else if (op == EQ) == pos {
            self.eqs.push(d);
        } else {
            self.nes.push(d);
        }
        Ok(())
    }
}

/// How the removal of equalities ends early.
enum Stop {
    NoSolution,
    TooLarge,
}

/// Remove the equalities. One with a coefficient of 1 or -1 is solved for
/// the first such atom and substituted everywhere; any other becomes two
/// inequalities.
fn elim_eqs<N: Number>(mut eqs: Vec<Form<N>>, mut les: Vec<Form<N>>) -> Result<Vec<Form<N>>, Stop> {
    for k in 0..eqs.len() {
        let e = &eqs[k];
        if e.ts.is_empty() {
            if e.c.is_zero() {
                continue;
            }
            return Err(Stop::NoSolution);
        }
        let g = e.gcd();
        if !e.c.rem_euclid(&g).is_zero() {
            return Err(Stop::NoSolution);
        }
        let e = Form {
            c: e.c.div_exact(&g),
            ts: e.ts.iter().map(|(i, a)| (*i, a.div_exact(&g))).collect(),
        };
        match e.ts.iter().find(|(_, a)| a.is_unit()) {
            Some((i, a)) => {
                let i = *i;
                let sol = e.without(i).scale(&a.neg());
                for f in eqs[k + 1..].iter_mut().chain(les.iter_mut()) {
                    *f = f.subst(i, &sol);
                }
                if !eqs[k + 1..].iter().chain(&les).all(Form::within) {
                    return Err(Stop::TooLarge);
                }
            }
            None => {
                let negated = e.scale(&N::minus_one());
                les.push(e);
                les.push(negated);
            }
        }
    }
    Ok(les)
}

/// The atom to eliminate: the one whose elimination makes the fewest rows,
/// and of those the first.
fn choose<N: Number>(natoms: u32, les: &[Form<N>]) -> Option<u32> {
    let mut best: Option<(u32, usize)> = None;
    for i in 0..natoms {
        let pos = les
            .iter()
            .filter(|f| f.sign(i) == Ordering::Greater)
            .count();
        let neg = les.iter().filter(|f| f.sign(i) == Ordering::Less).count();
        if pos + neg == 0 {
            continue;
        }
        if best.is_none_or(|(_, cost)| pos * neg < cost) {
            best = Some((i, pos * neg));
        }
    }
    best.map(|(i, _)| i)
}

/// Whether inequalities `f <= 0` have no integer solution, by eliminating
/// one atom at a time: each row in which it is positive is added to each
/// in which it is negative so that it cancels.
fn fm<N: Number>(natoms: u32, mut les: Vec<Form<N>>) -> Result<bool, TooLarge> {
    for _ in 0..=natoms {
        if les.len() > MAX_ROWS {
            return Ok(false);
        }
        let mut rows: Vec<Form<N>> = Vec::with_capacity(les.len());
        for f in &les {
            let f = f.tighten();
            if !rows.contains(&f) {
                rows.push(f);
            }
        }
        if !rows.iter().all(Form::within) {
            return Err(TooLarge);
        }
        if rows
            .iter()
            .any(|f| f.ts.is_empty() && f.c.sign() == Ordering::Greater)
        {
            return Ok(true);
        }
        rows.retain(|f| !f.ts.is_empty());
        let Some(i) = choose(natoms, &rows) else {
            return Ok(false);
        };
        let pos: Vec<&Form<N>> = rows
            .iter()
            .filter(|f| f.sign(i) == Ordering::Greater)
            .collect();
        let neg: Vec<&Form<N>> = rows
            .iter()
            .filter(|f| f.sign(i) == Ordering::Less)
            .collect();
        let mut next: Vec<Form<N>> = rows
            .iter()
            .filter(|f| f.sign(i) == Ordering::Equal)
            .cloned()
            .collect();
        if next.len() + pos.len() * neg.len() > MAX_ROWS {
            return Ok(false);
        }
        for p in &pos {
            for n in &neg {
                next.push(p.scale(&n.coeff(i).neg()).add(&n.scale(&p.coeff(i))));
            }
        }
        les = next;
    }
    Ok(false)
}

fn unsat<N: Number>(natoms: u32, eqs: &[Form<N>], les: &[Form<N>]) -> Result<bool, TooLarge> {
    match elim_eqs(eqs.to_vec(), les.to_vec()) {
        Err(Stop::NoSolution) => Ok(true),
        Err(Stop::TooLarge) => Err(TooLarge),
        Ok(les) => fm(natoms, les),
    }
}

/// `d != 0`: `d <= -1` or `d >= 1`.
fn ne_split<N: Number>(d: &Form<N>) -> (Side<N>, Side<N>) {
    let one = Form::constant(N::one());
    ((vec![], vec![d.add(&one)]), (vec![], vec![one.sub(d)]))
}

/// An atom `s` for `a - b`: `b <= a` and `s = a - b`, or `a < b` and
/// `s <= 0`. The second holds whether the difference stops at zero, as on
/// the naturals, or goes below it, as on the integers.
fn sub_split<N: Number>((i, fa, fb): &(u32, Form<N>, Form<N>)) -> (Side<N>, Side<N>) {
    (
        (vec![Form::atom(*i).sub(fa).add(fb)], vec![fb.sub(fa)]),
        (
            vec![],
            vec![fa.sub(fb).add(&Form::constant(N::one())), Form::atom(*i)],
        ),
    )
}

fn with<N: Number>(base: &[Form<N>], more: &[Form<N>]) -> Vec<Form<N>> {
    base.iter().chain(more).cloned().collect()
}

/// Use the case distinctions: where one side of a distinction has no
/// solution, the other holds and is assumed. This is repeated until there
/// is no solution at all or nothing more is learnt.
fn cases<N: Number>(
    natoms: u32,
    mut eqs: Vec<Form<N>>,
    mut les: Vec<Form<N>>,
    mut splits: Vec<(Side<N>, Side<N>)>,
) -> Result<bool, TooLarge> {
    for _ in 0..splits.len() {
        let mut rest = Vec::new();
        let mut changed = false;
        for (a, b) in splits {
            if unsat(natoms, &with(&eqs, &a.0), &with(&les, &a.1))? {
                eqs.extend(b.0);
                les.extend(b.1);
                changed = true;
            } else if unsat(natoms, &with(&eqs, &b.0), &with(&les, &b.1))? {
                eqs.extend(a.0);
                les.extend(a.1);
                changed = true;
            } else {
                rest.push((a, b));
            }
        }
        if !changed {
            return Ok(false);
        }
        if unsat(natoms, &eqs, &les)? {
            return Ok(true);
        }
        splits = rest;
    }
    Ok(false)
}

/// The procedure with one kind of number.
fn solve<N: Number>(st: &Store, known: &[TermId], q: TermId) -> Result<bool, TooLarge> {
    let mut p = Problem::<N>::new();
    for &f in known {
        p.assume(st, true, f)?;
    }
    p.assume(st, false, q)?;
    if p.props.iter().any(|&(t, b)| p.props.contains(&(t, !b))) {
        return Ok(true);
    }
    let splits: Vec<(Side<N>, Side<N>)> = p
        .nes
        .iter()
        .rev()
        .map(ne_split)
        .chain(p.subs.iter().rev().map(sub_split))
        .take(MAX_SPLITS)
        .collect();
    let side = |s: &Side<N>| s.0.iter().chain(&s.1).all(Form::within);
    if !splits.iter().all(|(a, b)| side(a) && side(b)) {
        return Err(TooLarge);
    }
    let natoms = p.atoms.len() as u32;
    Ok(unsat(natoms, &p.eqs, &p.les)? || cases(natoms, p.eqs, p.les, splits)?)
}

/// Whether `q` follows from `known` by linear arithmetic. Both are taken
/// as given: the caller has rewritten and evaluated them.
pub fn linear(st: &Store, known: &[TermId], q: TermId) -> bool {
    solve::<i128>(st, known, q)
        .or_else(|TooLarge| solve::<BigInt>(st, known, q))
        .unwrap_or_else(|TooLarge| unreachable!("integers of any size are never too large"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::Names;
    use num_bigint::BigInt;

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

    /// A literal: small, or with `large`, sometimes about 2^40 or about
    /// the largest `u64`, so that the procedure's arithmetic leaves
    /// `i128`.
    fn literal(st: &mut Store, rng: &mut Rng, large: bool) -> TermId {
        match rng.next(if large { 6 } else { 1 }) {
            1 => st.nat((1 << 40) + rng.next(7)),
            2 => st.nat(u64::MAX - rng.next(7)),
            _ => st.nat(rng.next(4)),
        }
    }

    fn arith(st: &mut Store, rng: &mut Rng, vars: &[TermId], depth: u32, large: bool) -> TermId {
        match rng.next(if depth == 0 { 3 } else { 8 }) {
            0 | 1 => vars[rng.next(vars.len() as u64) as usize],
            2 => literal(st, rng, large),
            k => {
                let a = arith(st, rng, vars, depth - 1, large);
                let b = arith(st, rng, vars, depth - 1, large);
                st.mk2([ADD, ADD, SUB, SUB, MUL][k as usize - 3], a, b)
            }
        }
    }

    fn prop(st: &mut Store, rng: &mut Rng, vars: &[TermId], large: bool) -> TermId {
        let a = arith(st, rng, vars, 2, large);
        let b = arith(st, rng, vars, 2, large);
        let p = st.mk2([LT, LE, EQ, NE][rng.next(4) as usize], a, b);
        if rng.next(4) == 0 { st.negated(p) } else { p }
    }

    /// The value of a term where the variables have the given values. With
    /// `natural`, a difference stops at zero.
    fn value(st: &Store, t: TermId, vars: &[TermId], at: &[i64], natural: bool) -> BigInt {
        if let Node::Nat(n) = st.node(t) {
            return n.into();
        }
        if let Some(i) = vars.iter().position(|&v| v == t) {
            return at[i].into();
        }
        let (op, a, b) = st.as_binary(t).expect("an operation");
        let (a, b) = (
            value(st, a, vars, at, natural),
            value(st, b, vars, at, natural),
        );
        match op {
            ADD => a + b,
            MUL => a * b,
            SUB if natural => (a - b).max(BigInt::ZERO),
            SUB => a - b,
            _ => unreachable!(),
        }
    }

    fn holds(st: &Store, t: TermId, vars: &[TermId], at: &[i64], natural: bool) -> bool {
        if let Node::App(f, x) = st.node(t)
            && st.node(f) == Node::Const(NOT)
        {
            return !holds(st, x, vars, at, natural);
        }
        let (op, a, b) = st.as_binary(t).expect("a comparison");
        let (a, b) = (
            value(st, a, vars, at, natural),
            value(st, b, vars, at, natural),
        );
        match op {
            LT => a < b,
            LE => a <= b,
            EQ => a == b,
            NE => a != b,
            _ => unreachable!(),
        }
    }

    /// Whatever `linear` proves is true wherever it can be tried: at every
    /// assignment of small values, for the naturals with a difference that
    /// stops at zero and for the integers with one that does not.
    #[test]
    fn what_linear_proves_is_true() {
        proved_is_true(false);
    }

    /// The same, with literals large enough that the procedure's
    /// arithmetic leaves `i128`.
    #[test]
    fn what_linear_proves_with_large_numbers_is_true() {
        proved_is_true(true);
    }

    fn proved_is_true(large: bool) {
        let mut names = Names::default();
        let mut st = Store::default();
        let vars: Vec<TermId> = ["a", "b", "c"]
            .iter()
            .map(|v| {
                let n = names.intern(v);
                st.var(n)
            })
            .collect();
        let mut rng = Rng(11);
        let (mut proved, mut from_facts_that_hold) = (0, 0);
        for round in 0..20000 {
            let facts: Vec<TermId> = (0..rng.next(4))
                .map(|_| prop(&mut st, &mut rng, &vars, large))
                .collect();
            let goal = prop(&mut st, &mut rng, &vars, large);
            if !linear(&st, &facts, goal) {
                continue;
            }
            proved += 1;
            for (natural, lo, hi) in [(true, 0i64, 5i64), (false, -3, 3)] {
                for a in lo..=hi {
                    for b in lo..=hi {
                        for c in lo..=hi {
                            let at = [a, b, c];
                            if facts.iter().all(|&f| holds(&st, f, &vars, &at, natural)) {
                                from_facts_that_hold += 1;
                                assert!(
                                    holds(&st, goal, &vars, &at, natural),
                                    "round {round}: proved, and false at {at:?} (natural: {natural})"
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(
            proved > 1000 && from_facts_that_hold > 10000,
            "the test proves too little to mean much: {proved}, {from_facts_that_hold}"
        );
    }

    /// Where the `i128` computation finishes, it gives the answer that
    /// integers of any size give; with large literals it sometimes does
    /// not finish, and the answer then comes from integers of any size.
    #[test]
    fn the_two_kinds_of_number_agree() {
        let mut names = Names::default();
        let mut st = Store::default();
        let vars: Vec<TermId> = ["a", "b", "c"]
            .iter()
            .map(|v| {
                let n = names.intern(v);
                st.var(n)
            })
            .collect();
        let mut rng = Rng(5);
        let (mut finished, mut too_large) = (0, 0);
        for round in 0..20000 {
            let large = round % 2 == 1;
            let facts: Vec<TermId> = (0..rng.next(4))
                .map(|_| prop(&mut st, &mut rng, &vars, large))
                .collect();
            let goal = prop(&mut st, &mut rng, &vars, large);
            let any = solve::<BigInt>(&st, &facts, goal).unwrap_or_else(|_| unreachable!());
            match solve::<i128>(&st, &facts, goal) {
                Ok(fast) => {
                    finished += 1;
                    assert_eq!(fast, any, "round {round}");
                }
                Err(TooLarge) => too_large += 1,
            }
            assert_eq!(linear(&st, &facts, goal), any, "round {round}");
        }
        assert!(
            finished > 10000 && too_large > 1000,
            "{finished}, {too_large}"
        );
    }

    /// Whether `k·x op n` follows from facts of the same shape.
    fn ask(
        facts: &[(crate::intern::Name, u128, u128)],
        goal: (crate::intern::Name, u128, u128),
    ) -> bool {
        let mut st = Store::default();
        let mut names = Names::default();
        let x = st.var(names.intern("x"));
        let cmp = |st: &mut Store, (op, k, n): (crate::intern::Name, u128, u128)| {
            let k = st.big_nat(k.into());
            let kx = st.mk2(MUL, k, x);
            let n = st.big_nat(n.into());
            st.mk2(op, kx, n)
        };
        let facts: Vec<TermId> = facts.iter().map(|&f| cmp(&mut st, f)).collect();
        let goal = cmp(&mut st, goal);
        linear(&st, &facts, goal)
    }

    /// Numbers of any size are reasoned with: the largest `u64`, the
    /// largest `u128`, and coefficients whose products leave `i128`.
    #[test]
    fn numbers_of_any_size() {
        let m = u128::from(u64::MAX);
        assert!(ask(&[(LT, 1, m)], (LE, 1, m - 1)));
        assert!(!ask(&[(LT, 1, m)], (LE, 1, m - 2)));
        let top = u128::MAX;
        assert!(ask(&[(LT, 1, top)], (LE, 1, top - 1)));
        assert!(!ask(&[(LT, 1, top)], (LE, 1, top - 2)));
        // a coefficient past what the procedure once allowed, once scaled
        let b = 1u128 << 62;
        assert!(ask(&[(LE, b, 6)], (LE, 2 * b, 12)));
        // large coefficients that differ between the fact and the goal
        let (p, q) = (m, m - 2);
        assert!(ask(&[(LE, p, 5 * p)], (LE, q, 5 * q)));
        assert!(!ask(&[(LE, p, 5 * p)], (LE, q, 5 * q - 1)));
    }

    /// More case distinctions than the limit: those past it are not used.
    #[test]
    fn the_limit_on_case_distinctions() {
        let narrowed = |excluded: u64| {
            let mut st = Store::default();
            let mut names = Names::default();
            let x = st.var(names.intern("x"));
            let zero = st.nat(0);
            let top = st.nat(excluded);
            let mut facts = vec![st.mk2(LE, zero, x), st.mk2(LT, x, top)];
            // every value but the last is ruled out, the lowest stated last
            for k in (0..excluded - 1).rev() {
                let k = st.nat(k);
                facts.push(st.mk2(NE, x, k));
            }
            let last = st.nat(excluded - 1);
            let goal = st.mk2(LE, last, x);
            linear(&st, &facts, goal)
        };
        assert!(narrowed(MAX_SPLITS as u64));
        assert!(!narrowed(MAX_SPLITS as u64 + 3));
    }
}
