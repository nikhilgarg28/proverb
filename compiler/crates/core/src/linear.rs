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
//! The procedure answers "proved" only when there is no solution. It is
//! not complete: it gives up past the limits below, it uses a case
//! distinction only where one side of it is ruled out, and over the
//! integers the elimination with rounding does not find every
//! contradiction.

use crate::intern::{ADD, EQ, FxMap, LE, LT, MUL, NE, NOT, SUB};
use crate::store::{Node, Store, TermId};

/// No constant or coefficient may be larger than this in size. A problem
/// in which one would be is not proved. Two numbers within the bound are
/// multiplied, and two such products added, without leaving `i128`.
const BOUND: i128 = 1 << 62;

/// The most inequalities a system may have, before and after an atom is
/// eliminated.
const MAX_ROWS: usize = 256;

/// The most case distinctions considered.
const MAX_SPLITS: usize = 16;

/// `c + Σ k·atom`. The terms are in order of atom, with no zero
/// coefficient.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Form {
    c: i128,
    ts: Vec<(u32, i128)>,
}

impl Form {
    fn constant(c: i128) -> Form {
        Form { c, ts: Vec::new() }
    }

    fn atom(i: u32) -> Form {
        Form {
            c: 0,
            ts: vec![(i, 1)],
        }
    }

    fn scale(&self, k: i128) -> Form {
        if k == 0 {
            return Form::constant(0);
        }
        Form {
            c: k * self.c,
            ts: self.ts.iter().map(|&(i, a)| (i, k * a)).collect(),
        }
    }

    fn add(&self, g: &Form) -> Form {
        let mut ts = Vec::with_capacity(self.ts.len() + g.ts.len());
        let (mut x, mut y) = (0, 0);
        while x < self.ts.len() && y < g.ts.len() {
            let ((i, a), (j, b)) = (self.ts[x], g.ts[y]);
            if i < j {
                ts.push((i, a));
                x += 1;
            } else if j < i {
                ts.push((j, b));
                y += 1;
            } else {
                if a + b != 0 {
                    ts.push((i, a + b));
                }
                x += 1;
                y += 1;
            }
        }
        ts.extend_from_slice(&self.ts[x..]);
        ts.extend_from_slice(&g.ts[y..]);
        Form {
            c: self.c + g.c,
            ts,
        }
    }

    fn sub(&self, g: &Form) -> Form {
        self.add(&g.scale(-1))
    }

    fn coeff(&self, i: u32) -> i128 {
        self.ts
            .iter()
            .find(|&&(j, _)| j == i)
            .map_or(0, |&(_, a)| a)
    }

    fn without(&self, i: u32) -> Form {
        Form {
            c: self.c,
            ts: self.ts.iter().copied().filter(|&(j, _)| j != i).collect(),
        }
    }

    fn within(&self) -> bool {
        self.c.abs() <= BOUND && self.ts.iter().all(|&(_, a)| a.abs() <= BOUND)
    }

    /// The greatest common divisor of the coefficients; 0 if there are none.
    fn gcd(&self) -> i128 {
        self.ts.iter().fold(0, |g, &(_, a)| gcd(g, a.abs()))
    }

    /// The form with `sol` in place of atom `i`.
    fn subst(&self, i: u32, sol: &Form) -> Form {
        let a = self.coeff(i);
        if a == 0 {
            return self.clone();
        }
        self.without(i).add(&sol.scale(a))
    }

    /// `f <= 0` over the integers, with the coefficients divided by their
    /// common divisor and the constant rounded up.
    fn tighten(&self) -> Form {
        let g = self.gcd();
        if g <= 1 {
            return self.clone();
        }
        Form {
            c: -((-self.c).div_euclid(g)),
            ts: self.ts.iter().map(|&(i, a)| (i, a / g)).collect(),
        }
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn checked(f: Form) -> Option<Form> {
    f.within().then_some(f)
}

/// One side of a case distinction: forms equal to zero and forms at most
/// zero.
type Side = (Vec<Form>, Vec<Form>);

/// What is assumed.
#[derive(Default)]
struct Problem {
    /// The atoms met so far, by term.
    atoms: FxMap<TermId, u32>,
    /// For each atom that is a difference `a - b`: the atom and the forms
    /// of `a` and `b`.
    subs: Vec<(u32, Form, Form)>,
    /// Forms equal to zero.
    eqs: Vec<Form>,
    /// Forms at most zero.
    les: Vec<Form>,
    /// Forms other than zero.
    nes: Vec<Form>,
    /// Propositions that are not arithmetic, with whether each holds.
    props: Vec<(TermId, bool)>,
}

impl Problem {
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
    fn lin(&mut self, st: &Store, t: TermId) -> Option<Form> {
        if let Node::Nat(n) = st.node(t) {
            return checked(Form::constant(i128::from(n)));
        }
        if matches!(st.node(t), Node::BigNat(_)) {
            return None; // deliberately beyond the separate coefficient limit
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
                return checked(fb.scale(fa.c));
            }
            if op == MUL && fb.ts.is_empty() {
                return checked(fa.scale(fb.c));
            }
            let (i, new) = self.atom(t);
            if new && op == SUB {
                self.subs.push((i, fa, fb));
            }
            return Some(Form::atom(i));
        }
        Some(Form::atom(self.atom(t).0))
    }

    /// Assume a proposition, or with `pos` false, its negation. `None`: a
    /// number went past the bound.
    fn assume(&mut self, st: &Store, pos: bool, t: TermId) -> Option<()> {
        match st.node(t) {
            Node::Bool(b) => {
                if b != pos {
                    self.les.push(Form::constant(1));
                }
                return Some(());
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
            return Some(());
        };
        let fa = self.lin(st, a)?;
        let fb = self.lin(st, b)?;
        let d = checked(fa.sub(&fb))?;
        let one = Form::constant(1);
        if op == LT {
            let f = if pos { d.add(&one) } else { d.scale(-1) };
            self.les.push(checked(f)?);
        } else if op == LE {
            let f = if pos { d } else { one.sub(&d) };
            self.les.push(checked(f)?);
        } else if (op == EQ) == pos {
            self.eqs.push(d);
        } else {
            self.nes.push(d);
        }
        Some(())
    }
}

/// Remove the equalities. One with a coefficient of 1 or -1 is solved for
/// the first such atom and substituted everywhere; any other becomes two
/// inequalities. `Err(true)`: there is no solution. `Err(false)`: a number
/// went past the bound.
fn elim_eqs(mut eqs: Vec<Form>, mut les: Vec<Form>) -> Result<Vec<Form>, bool> {
    for k in 0..eqs.len() {
        let e = &eqs[k];
        if e.ts.is_empty() {
            if e.c == 0 {
                continue;
            }
            return Err(true);
        }
        let g = e.gcd();
        if e.c.rem_euclid(g) != 0 {
            return Err(true);
        }
        let e = Form {
            c: e.c / g,
            ts: e.ts.iter().map(|&(i, a)| (i, a / g)).collect(),
        };
        match e.ts.iter().find(|&&(_, a)| a == 1 || a == -1) {
            Some(&(i, a)) => {
                let sol = e.without(i).scale(-a);
                for f in eqs[k + 1..].iter_mut().chain(les.iter_mut()) {
                    *f = f.subst(i, &sol);
                }
                if !eqs[k + 1..].iter().chain(&les).all(Form::within) {
                    return Err(false);
                }
            }
            None => {
                let negated = e.scale(-1);
                les.push(e);
                les.push(negated);
            }
        }
    }
    Ok(les)
}

/// The atom to eliminate: the one whose elimination makes the fewest rows,
/// and of those the first.
fn choose(natoms: u32, les: &[Form]) -> Option<u32> {
    let mut best: Option<(u32, usize)> = None;
    for i in 0..natoms {
        let pos = les.iter().filter(|f| f.coeff(i) > 0).count();
        let neg = les.iter().filter(|f| f.coeff(i) < 0).count();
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
fn fm(natoms: u32, mut les: Vec<Form>) -> bool {
    for _ in 0..=natoms {
        if les.len() > MAX_ROWS {
            return false;
        }
        let mut rows: Vec<Form> = Vec::with_capacity(les.len());
        for f in &les {
            let f = f.tighten();
            if !rows.contains(&f) {
                rows.push(f);
            }
        }
        if !rows.iter().all(Form::within) {
            return false;
        }
        if rows.iter().any(|f| f.ts.is_empty() && f.c > 0) {
            return true;
        }
        rows.retain(|f| !f.ts.is_empty());
        let Some(i) = choose(natoms, &rows) else {
            return false;
        };
        let pos: Vec<&Form> = rows.iter().filter(|f| f.coeff(i) > 0).collect();
        let neg: Vec<&Form> = rows.iter().filter(|f| f.coeff(i) < 0).collect();
        let mut next: Vec<Form> = rows.iter().filter(|f| f.coeff(i) == 0).cloned().collect();
        if next.len() + pos.len() * neg.len() > MAX_ROWS {
            return false;
        }
        for p in &pos {
            for n in &neg {
                next.push(p.scale(-n.coeff(i)).add(&n.scale(p.coeff(i))));
            }
        }
        les = next;
    }
    false
}

fn unsat(natoms: u32, eqs: &[Form], les: &[Form]) -> bool {
    match elim_eqs(eqs.to_vec(), les.to_vec()) {
        Err(b) => b,
        Ok(les) => fm(natoms, les),
    }
}

/// `d != 0`: `d <= -1` or `d >= 1`.
fn ne_split(d: &Form) -> (Side, Side) {
    let one = Form::constant(1);
    ((vec![], vec![d.add(&one)]), (vec![], vec![one.sub(d)]))
}

/// An atom `s` for `a - b`: `b <= a` and `s = a - b`, or `a < b` and
/// `s <= 0`. The second holds whether the difference stops at zero, as on
/// the naturals, or goes below it, as on the integers.
fn sub_split((i, fa, fb): &(u32, Form, Form)) -> (Side, Side) {
    (
        (vec![Form::atom(*i).sub(fa).add(fb)], vec![fb.sub(fa)]),
        (
            vec![],
            vec![fa.sub(fb).add(&Form::constant(1)), Form::atom(*i)],
        ),
    )
}

fn with(base: &[Form], more: &[Form]) -> Vec<Form> {
    base.iter().chain(more).cloned().collect()
}

/// Use the case distinctions: where one side of a distinction has no
/// solution, the other holds and is assumed. This is repeated until there
/// is no solution at all or nothing more is learnt.
fn cases(
    natoms: u32,
    mut eqs: Vec<Form>,
    mut les: Vec<Form>,
    mut splits: Vec<(Side, Side)>,
) -> bool {
    for _ in 0..splits.len() {
        let mut rest = Vec::new();
        let mut changed = false;
        for (a, b) in splits {
            if unsat(natoms, &with(&eqs, &a.0), &with(&les, &a.1)) {
                eqs.extend(b.0);
                les.extend(b.1);
                changed = true;
            } else if unsat(natoms, &with(&eqs, &b.0), &with(&les, &b.1)) {
                eqs.extend(a.0);
                les.extend(a.1);
                changed = true;
            } else {
                rest.push((a, b));
            }
        }
        if !changed {
            return false;
        }
        if unsat(natoms, &eqs, &les) {
            return true;
        }
        splits = rest;
    }
    false
}

/// Whether `q` follows from `known` by linear arithmetic. Both are taken
/// as given: the caller has rewritten and evaluated them.
pub fn linear(st: &Store, known: &[TermId], q: TermId) -> bool {
    let mut p = Problem::default();
    for &f in known {
        if p.assume(st, true, f).is_none() {
            return false;
        }
    }
    if p.assume(st, false, q).is_none() {
        return false;
    }
    if p.props.iter().any(|&(t, b)| p.props.contains(&(t, !b))) {
        return true;
    }
    let splits: Vec<(Side, Side)> = p
        .nes
        .iter()
        .rev()
        .map(ne_split)
        .chain(p.subs.iter().rev().map(sub_split))
        .take(MAX_SPLITS)
        .collect();
    let side = |s: &Side| s.0.iter().chain(&s.1).all(Form::within);
    if !splits.iter().all(|(a, b)| side(a) && side(b)) {
        return false;
    }
    let natoms = p.atoms.len() as u32;
    unsat(natoms, &p.eqs, &p.les) || cases(natoms, p.eqs, p.les, splits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::Names;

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

    fn arith(st: &mut Store, rng: &mut Rng, vars: &[TermId], depth: u32) -> TermId {
        match rng.next(if depth == 0 { 3 } else { 8 }) {
            0 | 1 => vars[rng.next(vars.len() as u64) as usize],
            2 => st.nat(rng.next(4)),
            k => {
                let a = arith(st, rng, vars, depth - 1);
                let b = arith(st, rng, vars, depth - 1);
                st.mk2([ADD, ADD, SUB, SUB, MUL][k as usize - 3], a, b)
            }
        }
    }

    fn prop(st: &mut Store, rng: &mut Rng, vars: &[TermId]) -> TermId {
        let a = arith(st, rng, vars, 2);
        let b = arith(st, rng, vars, 2);
        let p = st.mk2([LT, LE, EQ, NE][rng.next(4) as usize], a, b);
        if rng.next(4) == 0 { st.negated(p) } else { p }
    }

    /// The value of a term where the variables have the given values. With
    /// `natural`, a difference stops at zero.
    fn value(st: &Store, t: TermId, vars: &[TermId], at: &[i64], natural: bool) -> i64 {
        if let Node::Nat(n) = st.node(t) {
            return n as i64;
        }
        if let Some(i) = vars.iter().position(|&v| v == t) {
            return at[i];
        }
        let (op, a, b) = st.as_binary(t).expect("an operation");
        let (a, b) = (
            value(st, a, vars, at, natural),
            value(st, b, vars, at, natural),
        );
        match op {
            ADD => a + b,
            MUL => a * b,
            SUB if natural => (a - b).max(0),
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
                .map(|_| prop(&mut st, &mut rng, &vars))
                .collect();
            let goal = prop(&mut st, &mut rng, &vars);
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

    fn ask(
        facts: &[(crate::intern::Name, u64, u64)],
        goal: (crate::intern::Name, u64, u64),
    ) -> bool {
        let mut st = Store::default();
        let mut names = Names::default();
        let x = st.var(names.intern("x"));
        let cmp = |st: &mut Store, (op, k, n): (crate::intern::Name, u64, u64)| {
            let k = st.nat(k);
            let kx = st.mk2(MUL, k, x);
            let n = st.nat(n);
            st.mk2(op, kx, n)
        };
        let facts: Vec<TermId> = facts.iter().map(|&f| cmp(&mut st, f)).collect();
        let goal = cmp(&mut st, goal);
        linear(&st, &facts, goal)
    }

    /// A number past the bound is not reasoned with, and one at it is.
    #[test]
    fn the_bound_on_numbers() {
        let b = BOUND as u64;
        assert!(ask(&[(LT, 1, b - 2)], (LE, 1, b - 1)));
        assert!(!ask(&[(LT, 1, b)], (LE, 1, b + 1)));
        // within the bound as written, past it once scaled
        assert!(ask(&[(LE, 2, 6)], (LE, 1, 3)));
        assert!(!ask(&[(LE, b, 6)], (LE, 2 * b, 12)));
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
