//! The elimination of `logic.hole.linear.method` over rows of integers, and
//! which inequalities it added up to reach a contradiction.
//!
//! A row is `Σ e_j x_j <= r` over the atoms. The integers are `i128`, and
//! the whole search is done again with [`BigInt`] where one does not fit.

use super::{BITS, GaveUp};
use num_bigint::BigInt;
use num_traits::{CheckedAdd, CheckedMul, Euclid, Signed};
use std::collections::BTreeMap;

const ROWS: usize = 256;

pub(super) trait Number: Clone + Ord + Signed + Euclid + CheckedAdd + CheckedMul {
    fn of(n: &BigInt) -> Option<Self>;
    /// Whether the rows may hold it.
    fn fits(&self) -> bool;
}

impl Number for i128 {
    fn of(n: &BigInt) -> Option<i128> {
        n.try_into().ok().filter(i128::fits)
    }
    fn fits(&self) -> bool {
        // which has no absolute value
        *self != i128::MIN
    }
}

impl Number for BigInt {
    fn of(n: &BigInt) -> Option<BigInt> {
        Some(n.clone()).filter(BigInt::fits)
    }
    fn fits(&self) -> bool {
        self.bits() <= BITS
    }
}

/// `a * k + b * m`, if the rows may hold it.
fn combined<N: Number>(a: &N, k: &N, b: &N, m: &N) -> Option<N> {
    let sum = a.checked_mul(k)?.checked_add(&b.checked_mul(m)?)?;
    sum.fits().then_some(sum)
}

fn gcd<N: Number>(mut a: N, mut b: N) -> N {
    while !b.is_zero() {
        (a, b) = (b.clone(), a % b);
    }
    a
}

/// Divides the row by what its coefficients share, if that is more than 1:
/// their sum is then a multiple of it, so the bound may be rounded down.
pub(super) fn round<N: Number>(row: &mut [N]) -> Option<N> {
    let (_, e) = row.split_last()?;
    let mut shared = N::zero();
    for v in e.iter().filter(|v| !v.is_zero()) {
        shared = gcd(v.abs(), shared);
        if shared.is_one() {
            return None;
        }
    }
    if shared.is_zero() {
        return None;
    }
    for v in row {
        *v = v.div_euclid(&shared);
    }
    Some(shared)
}

/// Where a row comes from, the others named by their number.
pub(super) enum Step<N> {
    /// An inequality of the problem.
    Input(usize),
    /// `0 <= x` of an atom.
    Natural(usize),
    /// Two rows, each times a positive number.
    Sum([(usize, N); 2]),
    /// A row divided by what its coefficients share, its bound rounded down.
    Rounded(usize, N),
}

/// Positive multiples of rows that are no sums, by their numbers.
pub(super) type Parts<N> = BTreeMap<usize, N>;

#[derive(Clone, Copy)]
struct Row {
    /// Where its cells start.
    at: usize,
    /// Its number, the place of its step.
    id: usize,
}

/// Every row made so far. The cells of one are its coefficients and then
/// `r`.
pub(super) struct Rows<N> {
    atoms: usize,
    cells: Vec<N>,
    pub(super) steps: Vec<Step<N>>,
}

impl<N: Number> Rows<N> {
    pub(super) fn new(atoms: usize) -> Self {
        Rows {
            atoms,
            cells: vec![],
            steps: vec![],
        }
    }

    fn e(&self, row: Row) -> &[N] {
        &self.cells[row.at..row.at + self.atoms]
    }

    fn r(&self, row: Row) -> &N {
        &self.cells[row.at + self.atoms]
    }

    /// The row of the cells from `at` on, of which `step` says where they
    /// come from, rounded.
    fn row(&mut self, at: usize, step: Step<N>) -> Row {
        debug_assert_eq!(self.cells.len(), at + self.atoms + 1);
        self.steps.push(step);
        let id = self.steps.len() - 1;
        let Some(by) = round(&mut self.cells[at..]) else {
            return Row { at, id };
        };
        self.steps.push(Step::Rounded(id, by));
        Row { at, id: id + 1 }
    }

    /// `x * k + y * m`, the two numbers positive and divided by what they
    /// share.
    fn combine(&mut self, x: Row, k: N, y: Row, m: N) -> Result<Row, Stop> {
        let g = gcd(k.clone(), m.clone());
        let (k, m) = (k / g.clone(), m / g);
        let at = self.cells.len();
        for i in 0..=self.atoms {
            let cell = combined(&self.cells[x.at + i], &k, &self.cells[y.at + i], &m);
            self.cells.push(cell.ok_or(Stop::Large)?);
        }
        Ok(self.row(at, Step::Sum([(x.id, k), (y.id, m)])))
    }

    /// The row `id` as a sum of rows that are none, unless a multiple of one
    /// is too large.
    pub(super) fn parts(&self, id: usize) -> Option<Parts<N>> {
        let mut todo = Parts::from([(id, N::one())]);
        let mut parts = Parts::new();
        // A row's own rows come before it, so all that use it are done.
        while let Some((id, k)) = todo.pop_last() {
            let Step::Sum(of) = &self.steps[id] else {
                parts.insert(id, k);
                continue;
            };
            for (id, m) in of {
                let k = k.checked_mul(m)?;
                let sum = match todo.get(id) {
                    Some(sum) => sum.checked_add(&k)?,
                    None => k,
                };
                todo.insert(*id, sum);
            }
        }
        Some(parts)
    }
}

pub(super) enum Stop {
    /// A number does not fit.
    Large,
    GaveUp(GaveUp),
}

/// The number of a row that holds of no natural numbers, made of `inputs`
/// and of each atom's `0 <= x`.
pub(super) fn contradiction<N: Number>(
    rows: &mut Rows<N>,
    inputs: impl IntoIterator<Item = Vec<N>>,
) -> Result<usize, Stop> {
    let mut start = vec![];
    for (i, cells) in inputs.into_iter().enumerate() {
        let at = rows.cells.len();
        rows.cells.extend(cells);
        start.push(rows.row(at, Step::Input(i)));
    }
    for i in 0..rows.atoms {
        let at = rows.cells.len();
        rows.cells.resize(at + rows.atoms + 1, N::zero());
        rows.cells[at + i] = -N::one();
        start.push(rows.row(at, Step::Natural(i)));
    }
    eliminate(rows, start)
}

fn eliminate<N: Number>(t: &mut Rows<N>, mut rows: Vec<Row>) -> Result<usize, Stop> {
    let n = t.atoms;
    let mut named = vec![0usize; n];
    let mut inexact = false;
    loop {
        let none = |row: &&Row| t.r(**row).is_negative() && !t.e(**row).iter().any(N::is_negative);
        if let Some(row) = rows.iter().find(none) {
            return Ok(row.id);
        }
        // the strongest row for each list of coefficients
        rows.retain(|row| t.e(*row).iter().any(|v| !v.is_zero()));
        rows.sort_by(|a, b| (t.e(*a), t.r(*a)).cmp(&(t.e(*b), t.r(*b))));
        rows.dedup_by(|b, a| t.e(*a) == t.e(*b));
        if rows.len() > ROWS {
            return Err(Stop::GaveUp(GaveUp::Cap("rows", ROWS)));
        }
        // Omega's equality step: an equality (`e <= r` and `-e <= -r`)
        // with a unit coefficient eliminates its atom exactly. The atom the
        // fewest rows name goes first: of `x1 = a + b, x2 = x1 + a` that is
        // `x2`, and the others keep their unit coefficients, where `a` first
        // would leave `x2 = 2 * x1 - b`.
        named.fill(0);
        for row in &rows {
            for (count, v) in named.iter_mut().zip(t.e(*row)) {
                *count += usize::from(!v.is_zero());
            }
        }
        // The rows are in the order of their coefficients.
        let opposite = |x: Row| {
            let order = |y: &Row| {
                let e = t.e(x).iter().map(|v| -v.clone());
                t.e(*y).iter().cloned().cmp(e)
            };
            let y = rows[rows.binary_search_by(order).ok()?];
            (*t.r(y) == -t.r(x).clone()).then_some(y)
        };
        let mut equality: Option<(Row, Row, usize)> = None;
        for x in &rows {
            let e = t.e(*x);
            let units = (0..n).filter(|&j| e[j].abs().is_one());
            let Some(j) = units.min_by_key(|&j| named[j]) else {
                continue;
            };
            if equality.is_none_or(|(.., best)| named[j] < named[best])
                && let Some(y) = opposite(*x)
            {
                equality = Some((*x, y, j));
            }
        }
        if let Some((x, y, j)) = equality {
            let mut next = Vec::with_capacity(rows.len());
            for row in rows {
                if row.id == x.id || row.id == y.id {
                    continue;
                }
                let f = t.e(row)[j].clone();
                if f.is_zero() {
                    next.push(row);
                    continue;
                }
                // the side of the equality whose coefficient cancels `f`
                let side = if t.e(x)[j].is_positive() == f.is_positive() {
                    y
                } else {
                    x
                };
                next.push(t.combine(row, N::one(), side, f.abs())?);
            }
            rows = next;
            continue;
        }
        // Fourier–Motzkin: the atom whose elimination is exact, else the
        // one with the fewest new rows.
        let mut choice: Option<(bool, usize, usize)> = None;
        for j in 0..n {
            let (mut ups, mut downs) = (0, 0);
            let (mut unit_up, mut unit_down) = (true, true);
            for row in &rows {
                let a = &t.e(*row)[j];
                if a.is_positive() {
                    ups += 1;
                    unit_up &= a.is_one();
                } else if a.is_negative() {
                    downs += 1;
                    unit_down &= a.abs().is_one();
                }
            }
            if ups == 0 && downs == 0 {
                continue;
            }
            let exact = unit_up || unit_down;
            let cost = ups * downs;
            if choice.is_none_or(|(x, c, _)| (exact && !x) || (exact == x && cost < c)) {
                choice = Some((exact, cost, j));
            }
        }
        let Some((exact, _, j)) = choice else {
            return Err(Stop::GaveUp(if inexact {
                GaveUp::Inexact
            } else {
                GaveUp::NotImplied
            }));
        };
        inexact |= !exact;
        let (mut next, mut ups, mut downs) = (vec![], vec![], vec![]);
        for row in rows {
            let a = &t.e(row)[j];
            if a.is_positive() {
                ups.push(row);
            } else if a.is_negative() {
                downs.push(row);
            } else {
                next.push(row);
            }
        }
        for u in &ups {
            for d in &downs {
                if next.len() > ROWS {
                    return Err(Stop::GaveUp(GaveUp::Cap("rows", ROWS)));
                }
                let (a, b) = (t.e(*u)[j].clone(), t.e(*d)[j].abs());
                next.push(t.combine(*u, b, *d, a)?);
            }
        }
        rows = next;
    }
}
