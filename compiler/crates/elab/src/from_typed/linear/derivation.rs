//! Record the numeric elimination independently of its proof encoding.
//! One entry per original row, including a separate entry for each
//! tightening, keeps row accounting and elimination order unchanged.

use super::{BITS, Expr, Row, Z, fits, floor_div, form, gcd};
use num_traits::{One, Signed, Zero};

pub(super) enum Step {
    /// Upper bound on every coefficient and constant on either side,
    /// before subtracting the two sides.
    Input {
        largest: Z,
    },
    Sum {
        left: (usize, Z),
        right: (usize, Z),
    },
    Tighten {
        source: usize,
        divisor: Z,
    },
}

#[derive(Default)]
pub(super) struct Derivation {
    pub(super) steps: Vec<(Row, Step)>,
}

impl Derivation {
    fn push(&mut self, e: Vec<Z>, r: Z, step: Step) -> Row {
        let row = Row {
            e,
            r,
            id: self.steps.len(),
        };
        self.steps.push((row.clone(), step));
        row
    }

    /// Record all inputs before tightening any of them. Input indices
    /// then also index the source inequalities used to build the proof.
    pub(super) fn input(&mut self, l: &Expr, r: &Expr, n: usize) -> Option<Row> {
        let ((cl, kl), (cr, kr)) = (form(l, n)?, form(r, n)?);
        let largest = cl.iter().chain(&cr).chain([&kl, &kr]).max()?.clone();
        let e = cl.into_iter().zip(cr).map(|(a, b)| a - b).collect();
        Some(self.push(e, kr - kl, Step::Input { largest }))
    }

    pub(super) fn combine(&mut self, x: &Row, ka: &Z, y: &Row, kb: &Z) -> Option<Row> {
        let e: Vec<Z> = x.e.iter().zip(&y.e).map(|(a, b)| a * ka + b * kb).collect();
        let r = &x.r * ka + &y.r * kb;
        if !fits(&e, &r) {
            return None;
        }
        let row = self.push(
            e,
            r,
            Step::Sum {
                left: (x.id, ka.clone()),
                right: (y.id, kb.clone()),
            },
        );
        Some(self.tighten(row))
    }

    pub(super) fn tighten(&mut self, row: Row) -> Row {
        let g = row.e.iter().fold(Z::zero(), |g, v| gcd(g, v.abs()));
        if g <= Z::one() {
            return row;
        }
        let e = row.e.iter().map(|v| v / &g).collect();
        let r = floor_div(&row.r, &g);
        self.push(
            e,
            r,
            Step::Tighten {
                source: row.id,
                divisor: g,
            },
        )
    }

    /// A sum of positive multiples of inputs, or None to keep the
    /// canonical certificate. Every edge points backwards, so by the
    /// time we visit a row all its users have contributed their weights.
    pub(super) fn weights(&self, last: &Row) -> Option<Vec<(usize, Z)>> {
        let mut weights = vec![Z::zero(); last.id + 1];
        weights[last.id] = Z::one();
        let mut terms = Vec::new();
        let mut bound = Z::zero();
        for i in (0..=last.id).rev() {
            let w = std::mem::take(&mut weights[i]);
            if w.is_zero() {
                continue;
            }
            match &self.steps[i].1 {
                Step::Input { largest } => {
                    // Cancellation can hide large intermediate values.
                    // All unreduced sides are nonnegative, so this bounds
                    // every partial sum in any grouping of the inputs.
                    bound += largest * &w;
                    if bound.bits() > BITS {
                        return None;
                    }
                    terms.push((i, w));
                }
                Step::Sum { left, right } => {
                    for (j, k) in [left, right] {
                        weights[*j] += k * &w;
                        if weights[*j].bits() > BITS {
                            return None;
                        }
                    }
                }
                // Rounding is not a linear combination. Unused cuts
                // have zero weight and never reach this branch.
                Step::Tighten { .. } => return None,
            }
        }
        (!terms.is_empty()).then_some(terms)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn literal(n: Z) -> Expr {
        Expr::Lit(super::super::num(&n), n)
    }

    #[test]
    fn shared_predecessors_contribute_once_with_the_sum_of_their_weights() {
        let mut d = Derivation::default();
        let zero = literal(Z::zero());
        let one = literal(Z::one());
        let a = d.input(&zero, &one, 0).unwrap();
        let b = d.input(&one, &zero, 0).unwrap();
        let _unused = d.input(&one, &one, 0).unwrap();
        let sum = d.combine(&a, &2.into(), &b, &3.into()).unwrap();
        let last = d.combine(&sum, &5.into(), &a, &7.into()).unwrap();
        let mut weights = d.weights(&last).unwrap();
        weights.sort();
        assert_eq!(weights, [(a.id, 17.into()), (b.id, 15.into())]);
    }

    #[test]
    fn only_reachable_tightenings_require_canonical_rows() {
        let mut d = Derivation::default();
        let a = d.push(
            vec![2.into()],
            (-3).into(),
            Step::Input { largest: 3.into() },
        );
        let b = d.push(
            vec![(-1).into()],
            1.into(),
            Step::Input { largest: 1.into() },
        );
        let cut = d.tighten(a.clone());
        assert_eq!(cut.r, (-2).into());
        // An unrelated cut earlier in the trace cannot force fallback.
        let independent = d.combine(&b, &Z::one(), &a, &Z::one()).unwrap();
        assert!(d.weights(&independent).is_some());
        let last = d.combine(&cut, &Z::one(), &b, &Z::one()).unwrap();
        assert!(d.weights(&last).is_none());
    }

    #[test]
    fn cancellation_cannot_hide_excessive_unreduced_sums_or_weights() {
        let mut d = Derivation::default();
        let big = Z::one() << (BITS - 1);
        let term = literal(big.clone());
        let a = d.input(&term, &term, 0).unwrap();
        let zero = literal(Z::zero());
        let b = d.input(&zero, &zero, 0).unwrap();
        let doubled = d.combine(&a, &2.into(), &b, &Z::one()).unwrap();
        assert!(d.weights(&doubled).is_none());
        let large = d.combine(&b, &big, &a, &Z::one()).unwrap();
        assert!(d.weights(&large).is_some());
        let last = d.combine(&large, &2.into(), &b, &Z::one()).unwrap();
        assert!(d.weights(&last).is_none());
    }
}
