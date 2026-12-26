//! Which facts can take part in a refutation (`logic.hole.linear.facts`).
//!
//! An unknown that no fact bounds from above may be as large as any fact
//! needs, so the facts that name it hold whatever the others say. One that
//! no fact bounds from below, other than by `0`, may be `0`, and then a fact
//! that bounds only such unknowns holds too. The contradiction, if there is
//! one, is in the facts that are left, of which the same may be true again.

use super::eliminate::Number;
use super::{Atoms, Fact, Named, less};
use crate::from_typed::term::{Tm, tm};
use num_bigint::BigInt;
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;

/// A fact as a row: the unknowns that it bounds from above and those it
/// bounds from below, and whether it holds where the first are all `0`.
struct Row {
    above: Vec<usize>,
    below: Vec<usize>,
    at_zero: bool,
}

#[derive(Default)]
struct Unknown {
    /// How many of the facts left bound it from above and from below.
    above: usize,
    below: usize,
    /// A case split may still bound it.
    open: bool,
    rows: Vec<usize>,
}

#[derive(Default)]
struct Unknowns {
    ids: FxMap<Tm, usize>,
    all: Vec<Unknown>,
}

impl Unknowns {
    fn id(&mut self, atom: Tm) -> usize {
        *self.ids.entry(atom).or_insert_with(|| {
            self.all.push(Unknown::default());
            self.all.len() - 1
        })
    }
}

/// By index, whether a fact can take part in a refutation of them all. The
/// first `kept` of them count as if they could.
pub(super) fn useful(st: &mut Store, named: &mut Named, facts: &[Fact], kept: usize) -> Vec<bool> {
    let mut unknowns = Unknowns::default();
    let rows: Vec<Option<Row>> = facts
        .iter()
        .map(|f| match *f {
            Fact::Le(a, b, _) => row(st, a, b, &mut unknowns),
            Fact::Ne(..) => None,
        })
        .collect();
    for (i, (fact, row)) in facts.iter().zip(&rows).enumerate() {
        let sides = named.sides(st, *fact);
        for side in &sides {
            for &(a, b) in &side.subtractions {
                let diff = tm!(st, ["Nat.sub" a b]);
                let of = [a, b].map(|t| named.of(st, t));
                for atom in of.iter().flat_map(|names| &names.atoms).chain([&diff]) {
                    let id = unknowns.id(*atom);
                    unknowns.all[id].open = true;
                }
            }
            if row.is_none() {
                for atom in &side.atoms {
                    let id = unknowns.id(*atom);
                    unknowns.all[id].open = true;
                }
            }
        }
        if let Some(row) = row {
            for &x in &row.above {
                unknowns.all[x].above += 1;
                unknowns.all[x].rows.push(i);
            }
            for &x in &row.below {
                unknowns.all[x].below += 1;
                unknowns.all[x].rows.push(i);
            }
        }
    }
    let mut useful = vec![true; facts.len()];
    let mut todo: Vec<usize> = (kept..facts.len()).collect();
    while let Some(i) = todo.pop() {
        let Some(row) = &rows[i] else { continue };
        let unknown = |x: &usize| &unknowns.all[*x];
        let holds = row
            .below
            .iter()
            .any(|x| unknown(x).above == 0 && !unknown(x).open)
            || row.at_zero
                && row
                    .above
                    .iter()
                    .all(|x| unknown(x).below == 0 && !unknown(x).open);
        if !useful[i] || !holds {
            continue;
        }
        useful[i] = false;
        for (of, above) in [(&row.above, true), (&row.below, false)] {
            for &x in of {
                let unknown = &mut unknowns.all[x];
                let count = if above {
                    &mut unknown.above
                } else {
                    &mut unknown.below
                };
                *count -= 1;
                if *count == 0 {
                    todo.extend(unknown.rows.iter().filter(|i| **i >= kept));
                }
            }
        }
    }
    useful
}

/// `a <= b` as a row, unless a limit leaves it unread.
fn row(st: &Store, a: Tm, b: Tm, unknowns: &mut Unknowns) -> Option<Row> {
    let mut atoms = Atoms::default();
    let (a, b) = (atoms.read(st, a).ok()?, atoms.read(st, b).ok()?);
    let signs = signs::<i128>(&atoms, a, b).or_else(|| signs::<BigInt>(&atoms, a, b))?;
    let (bound, signs) = signs.split_last()?;
    let mut row = Row {
        above: vec![],
        below: vec![],
        at_zero: *bound >= 0,
    };
    for (atom, sign) in atoms.terms.iter().zip(signs) {
        match sign {
            0 => {}
            1 => row.above.push(unknowns.id(*atom)),
            _ => row.below.push(unknowns.id(*atom)),
        }
    }
    Some(row)
}

/// The signs of the coefficients of `a <= b` and of its bound.
fn signs<N: Number>(atoms: &Atoms, a: usize, b: usize) -> Option<Vec<i8>> {
    let forms = atoms.forms::<N>()?;
    let row = less(&forms[a], &forms[b], N::zero())?;
    let sign = |v: &N| i8::from(v.is_positive()) - i8::from(v.is_negative());
    Some(row.iter().map(sign).collect())
}

#[cfg(test)]
mod tests {
    use super::super::c;
    use super::super::written::*;
    use super::{Fact, Named, useful};

    #[test]
    fn a_fact_that_some_value_of_an_unknown_always_meets_is_no_use() {
        let st = &mut c::new_store();
        let minus = |a, b| apps(konst("Nat.sub"), [a, b]);
        let mut facts = vec![];
        for (i, (a, b)) in [
            // `x` lies between two numbers.
            (nat(3), var("x")),
            (var("x"), nat(5)),
            // Nothing bounds `m` from below, or then `n`.
            (var("m"), var("x")),
            (var("n"), add(var("m"), nat(1))),
            // `0` is too large for `p`.
            (succ(var("p")), nat(0)),
            // Nothing bounds `q` from above, so it may exceed `x`.
            (var("x"), var("q")),
            // The cases of `y - z` bound both, and those of `v !== w` do.
            (minus(var("y"), var("z")), var("x")),
            (var("y"), var("x")),
            (var("v"), var("x")),
        ]
        .into_iter()
        .enumerate()
        {
            facts.push(fact(st, &a, &b, &format!("h{i}")));
        }
        let Fact::Le(v, w, h) = fact(st, &var("v"), &var("w"), "ne") else {
            unreachable!()
        };
        facts.push(Fact::Ne(v, w, h));
        let named = &mut Named::default();
        let (yes, no) = (true, false);
        assert_eq!(
            useful(st, named, &facts, 0),
            [yes, yes, no, no, yes, no, yes, yes, yes, yes]
        );
        // The denied goal stays, and what it bounds.
        facts.swap(0, 3);
        assert_eq!(
            useful(st, named, &facts, 1),
            [yes, yes, yes, yes, yes, no, yes, yes, yes, yes]
        );
    }
}
