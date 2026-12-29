//! What `linear` hands the kernel (`logic.hole.linear.certificate`):
//! `Lin.holds s c`, a statement about natural numbers and the steps that
//! prove it, each written as a numeral, at the program's atoms and facts.
//! The kernel reads both and adds up the comparisons itself.
//! `lean/Proverb/LinearCertificate.lean` says how they are written.

use super::eliminate::{self, Number, Parts, Rows, Step, Stop};
use super::{Atoms, ExprId, Fact, GaveUp, Kind, decided, less, mk, num};
use num_bigint::BigInt;
use proverb_core::chapter13::Tm;
use proverb_store::terms::Store;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{Octal, Write};

/// `x <= y` for the `goal`, or `False` without one, from the `facts` that are
/// comparisons.
pub(super) fn prove(st: &mut Store, facts: &[Fact], goal: Option<(Tm, Tm)>) -> Result<Tm, GaveUp> {
    let mut atoms = Atoms::default();
    let mut read = |a: Tm, b: Tm| Ok((atoms.read(st, a)?, atoms.read(st, b)?));
    let goal = goal.map(|(x, y)| read(x, y)).transpose()?;
    let (mut sides, mut proofs) = (vec![], vec![]);
    for fact in facts {
        if let Fact::Le(a, b, proof) = *fact {
            sides.push(read(a, b)?);
            proofs.push(proof);
        }
    }
    let problem = Problem {
        atoms: &atoms,
        facts: sides,
        goal,
    };
    let found = match problem.refute::<i128>() {
        Err(Stop::Large) => problem.refute::<BigInt>(),
        found => found,
    };
    let certificate = found.map_err(|stop| match stop {
        Stop::Large => GaveUp::Cap("coefficient bits", super::BITS as usize),
        Stop::GaveUp(GaveUp::NotImplied | GaveUp::Inexact) if atoms.too_large => {
            GaveUp::Cap("terms in one sum", super::TERMS as usize)
        }
        Stop::GaveUp(GaveUp::NotImplied | GaveUp::Inexact) if !atoms.nonlinear.is_empty() => {
            GaveUp::NonLinear(atoms.nonlinear.clone())
        }
        Stop::GaveUp(why) => why,
    })?;
    let holds = mk::c(st, "Lin.holds", &[]);
    let (s, c) = (num(st, certificate.statement), num(st, certificate.steps));
    let mut args = vec![s, c, decided(st, true)];
    args.extend(certificate.atoms.iter().map(|i| atoms.terms[*i]));
    args.extend(certificate.facts.iter().map(|i| proofs[*i]));
    Ok(mk::apps(st, holds, args))
}

/// Comparisons `l <= r` of sums that [`Atoms`] read.
struct Problem<'a> {
    atoms: &'a Atoms,
    facts: Vec<(ExprId, ExprId)>,
    goal: Option<(ExprId, ExprId)>,
}

struct Certificate {
    statement: String,
    steps: String,
    /// The atoms and the facts that the statement is about, in its order.
    atoms: Vec<usize>,
    facts: Vec<usize>,
}

impl Problem<'_> {
    fn refute<N: Number + Octal>(&self) -> Result<Certificate, Stop> {
        let forms = self.atoms.forms::<N>().ok_or(Stop::Large)?;
        let less = |l: ExprId, r: ExprId, by| less(&forms[l], &forms[r], by).ok_or(Stop::Large);
        let mut inputs = vec![];
        for &(l, r) in &self.facts {
            inputs.push(less(l, r, N::zero())?);
        }
        // the denied goal, `r + 1 <= l`
        if let Some((l, r)) = self.goal {
            inputs.push(less(r, l, N::one())?);
        }
        let mut rows = Rows::new(self.atoms.terms.len());
        let last = eliminate::contradiction(&mut rows, inputs)?;
        self.certificate(&rows, last).ok_or(Stop::Large)
    }

    /// The certificate that the row `last` is a contradiction, unless a
    /// multiple in it is too large.
    fn certificate<N: Number + Octal>(&self, rows: &Rows<N>, last: usize) -> Option<Certificate> {
        // The kernel is told what each rounded row is a sum of, and then what
        // the last one is.
        let end = rows.parts(last)?;
        let mut rounded: BTreeMap<usize, (Parts<N>, &N)> = BTreeMap::new();
        let mut todo: Vec<usize> = end.keys().copied().collect();
        let mut facts = BTreeSet::new();
        while let Some(id) = todo.pop() {
            match &rows.steps[id] {
                Step::Input(i) if *i < self.facts.len() => {
                    facts.insert(*i);
                }
                Step::Rounded(of, by) if !rounded.contains_key(&id) => {
                    let parts = rows.parts(*of)?;
                    todo.extend(parts.keys());
                    rounded.insert(id, (parts, by));
                }
                _ => {}
            }
        }
        let facts: Vec<usize> = facts.into_iter().collect();

        let mut statement = Statement::new(self.atoms);
        for &i in &facts {
            let (l, r) = self.facts[i];
            statement.sum(l);
            statement.sum(r);
            word(&mut statement.words, 6, &[]);
        }
        if let Some((l, r)) = self.goal {
            statement.sum(l);
            statement.sum(r);
        }

        // Where each row stands among the kernel's: the facts, the denied
        // goal and the rounded ones.
        let start = facts.len() + usize::from(self.goal.is_some());
        let mut places: BTreeMap<usize, usize> = BTreeMap::new();
        let mut steps = String::new();
        let mut add_up = |steps: &mut String, parts: &Parts<N>, places: &BTreeMap<_, _>| {
            let count = start + places.len();
            for (id, k) in parts {
                let place = match &rows.steps[*id] {
                    Step::Natural(i) => {
                        word(steps, 1, &[&statement.atom(*i), k]);
                        continue;
                    }
                    Step::Input(i) => facts.binary_search(i).unwrap_or(facts.len()),
                    _ => places[id],
                };
                word(steps, 0, &[&(count - 1 - place), k]);
            }
        };
        for (id, (parts, by)) in &rounded {
            add_up(&mut steps, parts, &places);
            word(&mut steps, 2, &[by]);
            word(&mut steps, 3, &[]);
            places.insert(*id, start + places.len());
        }
        add_up(&mut steps, &end, &places);

        let mut digits = String::new();
        word(&mut digits, statement.order.len(), &[]);
        digits.push_str(&statement.words);
        Some(Certificate {
            statement: digits,
            steps,
            atoms: statement.order,
            facts,
        })
    }
}

/// Adds a word to a numeral: a `9` before it and an `8` between its numbers,
/// which are in base 8.
fn word(digits: &mut String, first: usize, rest: &[&dyn Octal]) {
    write!(digits, "9{first:o}").expect("a string");
    for n in rest {
        write!(digits, "8{n:o}").expect("a string");
    }
}

/// The words of a statement, whose atoms are numbered as they come.
struct Statement<'a> {
    of: &'a Atoms,
    words: String,
    order: Vec<usize>,
    numbers: Vec<Option<usize>>,
}

impl<'a> Statement<'a> {
    fn new(of: &'a Atoms) -> Self {
        Statement {
            of,
            words: String::new(),
            order: vec![],
            numbers: vec![None; of.terms.len()],
        }
    }

    fn atom(&mut self, i: usize) -> usize {
        *self.numbers[i].get_or_insert_with(|| {
            self.order.push(i);
            self.order.len() - 1
        })
    }

    fn sum(&mut self, e: ExprId) {
        match &self.of.exprs[e].kind {
            Kind::Lit(n) => word(&mut self.words, 0, &[n]),
            Kind::Atom(i) => {
                let i = self.atom(*i);
                word(&mut self.words, 1, &[&i]);
            }
            Kind::Succ(a) => {
                self.sum(*a);
                word(&mut self.words, 2, &[]);
            }
            Kind::Add(a, b) => {
                self.sum(*a);
                self.sum(*b);
                word(&mut self.words, 3, &[]);
            }
            Kind::Mul { k, of, right } => {
                self.sum(*of);
                word(&mut self.words, 4 + usize::from(*right), &[k]);
            }
        }
    }
}
