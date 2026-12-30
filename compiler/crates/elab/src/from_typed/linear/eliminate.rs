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

/// Some of the atoms, of which there are at most 64 ([`super::ATOMS`]).
#[derive(Clone, Copy, Default, PartialEq)]
struct Atoms(u64);

impl Atoms {
    fn has(self, j: usize) -> bool {
        self.0 >> j & 1 == 1
    }

    fn iter(self) -> impl Iterator<Item = usize> {
        let mut left = self.0;
        std::iter::from_fn(move || {
            let j = left.trailing_zeros() as usize;
            left &= left.checked_sub(1)?;
            Some(j)
        })
    }
}

#[derive(Clone, Copy)]
struct Row {
    /// Where its cells start.
    at: usize,
    /// Its number, the place of its step.
    id: usize,
    /// The atoms whose coefficients are above and below zero, and those
    /// whose are `1` or `-1`.
    above: Atoms,
    below: Atoms,
    units: Atoms,
}

impl Row {
    /// The atoms it names.
    fn names(self) -> Atoms {
        Atoms(self.above.0 | self.below.0)
    }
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

    /// The coefficients of two rows, without the zeros that both start with.
    fn both(&self, a: Row, b: Row) -> (&[N], &[N]) {
        let same = (a.names().0 | b.names().0).trailing_zeros() as usize;
        let same = same.min(self.atoms);
        (&self.e(a)[same..], &self.e(b)[same..])
    }

    /// The row of the cells from `at` on, which name no atoms but those of
    /// `named`, rounded. `step` says where they come from.
    fn row(&mut self, at: usize, named: Atoms, step: Step<N>) -> Row {
        debug_assert_eq!(self.cells.len(), at + self.atoms + 1);
        self.steps.push(step);
        let id = self.steps.len() - 1;
        let row = self.signed(at, id, named);
        // Next to a `1` there is nothing to divide by.
        if row.units.0 != 0 {
            return row;
        }
        let Some(by) = round(&mut self.cells[at..]) else {
            return row;
        };
        self.steps.push(Step::Rounded(id, by));
        self.signed(at, id + 1, named)
    }

    /// The row `id` as it stands: it reads the signs of its coefficients.
    fn signed(&self, at: usize, id: usize, named: Atoms) -> Row {
        let (mut above, mut below, mut units) = (0, 0, 0);
        for j in named.iter() {
            let v = &self.cells[at + j];
            above |= u64::from(v.is_positive()) << j;
            below |= u64::from(v.is_negative()) << j;
            units |= u64::from(v.abs().is_one()) << j;
        }
        Row {
            at,
            id,
            above: Atoms(above),
            below: Atoms(below),
            units: Atoms(units),
        }
    }

    /// `x * k + y * m`, the two numbers positive and divided by what they
    /// share.
    fn combine(&mut self, x: Row, k: N, y: Row, m: N) -> Result<Row, Stop> {
        let g = gcd(k.clone(), m.clone());
        let (k, m) = (k / g.clone(), m / g);
        let at = self.cells.len();
        self.cells.resize(at + self.atoms + 1, N::zero());
        let named = Atoms(x.names().0 | y.names().0);
        for i in named.iter().chain([self.atoms]) {
            let cell = combined(&self.cells[x.at + i], &k, &self.cells[y.at + i], &m);
            self.cells[at + i] = cell.ok_or(Stop::Large)?;
        }
        Ok(self.row(at, named, Step::Sum([(x.id, k), (y.id, m)])))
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
    inputs: Vec<Vec<N>>,
) -> Result<usize, Stop> {
    let all = Atoms((0..rows.atoms).fold(0, |all, j| all | 1 << j));
    let count = inputs.len() + rows.atoms;
    // Most problems make no more than twice the rows they start with.
    rows.cells.reserve(3 * count * (rows.atoms + 1));
    rows.steps.reserve(3 * count);
    let mut start = Vec::with_capacity(count);
    for (i, cells) in inputs.into_iter().enumerate() {
        let at = rows.cells.len();
        rows.cells.extend(cells);
        start.push(rows.row(at, all, Step::Input(i)));
    }
    for i in 0..rows.atoms {
        let at = rows.cells.len();
        rows.cells.resize(at + rows.atoms + 1, N::zero());
        rows.cells[at + i] = -N::one();
        start.push(rows.row(at, Atoms(1 << i), Step::Natural(i)));
    }
    eliminate(rows, start)
}

fn eliminate<N: Number>(t: &mut Rows<N>, mut rows: Vec<Row>) -> Result<usize, Stop> {
    let n = t.atoms;
    let mut named = vec![0usize; n];
    let mut inexact = false;
    loop {
        let none = |row: &&Row| t.r(**row).is_negative() && row.below.0 == 0;
        if let Some(row) = rows.iter().find(none) {
            return Ok(row.id);
        }
        // the strongest row for each list of coefficients
        rows.retain(|row| row.names().0 != 0);
        rows.sort_by(|a, b| {
            let (x, y) = t.both(*a, *b);
            x.cmp(y).then_with(|| t.r(*a).cmp(t.r(*b)))
        });
        rows.dedup_by(|b, a| (a.above, a.below) == (b.above, b.below) && t.e(*a) == t.e(*b));
        if rows.len() > ROWS {
            return Err(Stop::GaveUp(GaveUp::Cap("rows", ROWS)));
        }
        // Omega's equality step: an equality (`e <= r` and `-e <= -r`)
        // with a unit coefficient eliminates its atom exactly. The atom the
        // fewest rows name goes first: of `x1 = a + b, x2 = x1 + a` that is
        // `x2`, and the others keep their unit coefficients, where `a` first
        // would leave `x2 = 2 * x1 - b`.
        named.fill(0);
        for j in rows.iter().flat_map(|row| row.names().iter()) {
            named[j] += 1;
        }
        let opposite = |x: Row| {
            rows.iter().copied().find(|y| {
                (y.above, y.below, y.units) == (x.below, x.above, x.units)
                    && (x.names().iter()).all(|j| t.e(*y)[j] == -t.e(x)[j].clone())
            })
        };
        let mut equality: Option<(Row, Row, usize)> = None;
        for x in &rows {
            let Some(j) = x.units.iter().min_by_key(|&j| named[j]) else {
                continue;
            };
            if equality.is_none_or(|(.., best)| named[j] < named[best])
                && let Some(y) = opposite(*x)
                && *t.r(y) == -t.r(*x).clone()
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
                if !row.names().has(j) {
                    next.push(row);
                    continue;
                }
                // the side of the equality whose coefficient cancels it
                let side = if x.above.has(j) == row.above.has(j) {
                    y
                } else {
                    x
                };
                let f = t.e(row)[j].abs();
                next.push(t.combine(row, N::one(), side, f)?);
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
                if row.above.has(j) {
                    ups += 1;
                    unit_up &= row.units.has(j);
                } else if row.below.has(j) {
                    downs += 1;
                    unit_down &= row.units.has(j);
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
            if row.above.has(j) {
                ups.push(row);
            } else if row.below.has(j) {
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
