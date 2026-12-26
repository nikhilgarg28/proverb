//! Certificates of linear arithmetic (`logic.hole.linear.certificate`): the
//! statement `Lin.Holds s` and the verdict `Lin.ok s c` at numerals. Trusted
//! to compute what `lean/Proverb/LinearCertificate.lean` defines, which
//! proves `Lin.holds`, that a statement whose steps check is true.
//! `cargo xtask diff-proof` compares the two.
use super::{Id, Kernel, Node, PAYLOADS};
use num_bigint::{BigInt, BigUint};
use num_traits::{CheckedAdd, CheckedMul, CheckedSub, Euclid, Num};

/// The words of a numeral, from its decimal digits: a `9` stands before each
/// word and an `8` between two of its numbers, which are in base 8. The first
/// number says what a word is, and the others follow as written.
fn words(digits: &str) -> impl Iterator<Item = (Option<usize>, Vec<&str>)> {
    digits.split('9').skip(1).map(|word| {
        let mut numbers = word.split('8');
        let first = numbers.next().and_then(index);
        (first, numbers.collect())
    })
}

/// A number of a word, 0 where nothing is written.
fn natural<N: Num>(digits: &str) -> Option<N> {
    if digits.is_empty() {
        return Some(N::zero());
    }
    N::from_str_radix(digits, 8).ok()
}

/// The same, if it can count anything here.
fn index(digits: &str) -> Option<usize> {
    natural(digits)
}

/// One word of a statement, which is in postfix form.
enum Word<'a> {
    Num(&'a str),
    Atom(usize),
    Succ,
    Add,
    /// `k * a`
    Mul(&'a str),
    /// `a * k`
    MulR(&'a str),
    /// The two sums before it are a fact, `l <= r`. Two at the end are the
    /// goal.
    Fact,
}

/// The number of atoms and the words of the statement `digits`.
fn statement(digits: &str) -> Option<(usize, Vec<Word<'_>>)> {
    let mut words = words(digits);
    let (atoms, rest) = words.next()?;
    let atoms = atoms?;
    let words = words.map(|(kind, rest)| match (kind?, rest.as_slice()) {
        (0, [n]) => Some(Word::Num(n)),
        (1, [i]) => index(i).filter(|i| *i < atoms).map(Word::Atom),
        (2, []) => Some(Word::Succ),
        (3, []) => Some(Word::Add),
        (4, [k]) => Some(Word::Mul(k)),
        (5, [k]) => Some(Word::MulR(k)),
        (6, []) => Some(Word::Fact),
        _ => None,
    });
    let words = words.collect::<Option<Vec<_>>>()?;
    // no more atoms than words, so that a row is no longer than its statement
    (rest.is_empty() && atoms <= words.len()).then_some((atoms, words))
}

impl Kernel {
    /// `Lin.Holds` of the numeral `digits`, which says nothing if it writes no
    /// statement.
    pub(super) fn linear_statement(&mut self, digits: &str) -> Id {
        self.stated(digits).unwrap_or_else(|| self.constant("True"))
    }

    /// For all atoms, `l <= r` of each fact implies that of the goal, or
    /// `False` without one.
    fn stated(&mut self, digits: &str) -> Option<Id> {
        let (atoms, words) = statement(digits)?;
        let [nat, succ, add, mul, le] =
            ["Nat", "Nat.succ", "Nat.add", "Nat.mul", "Nat.le"].map(|n| self.constant(n));
        let (mut sums, mut facts): (Vec<Id>, Vec<Id>) = (vec![], vec![]);
        for word in words {
            let sum = match word {
                Word::Num(n) => self.octal(n)?,
                // under the atoms after it and the facts so far
                Word::Atom(i) => {
                    let binders = atoms - 1 - i + facts.len();
                    let index = u32::try_from(binders).ok().filter(|i| *i < PAYLOADS)?;
                    self.intern(Node::Bound(index))
                }
                Word::Succ => {
                    let a = sums.pop()?;
                    self.app(succ, a)
                }
                Word::Add => {
                    let (b, a) = (sums.pop()?, sums.pop()?);
                    self.apps(add, &[a, b])
                }
                Word::Mul(k) => {
                    let (k, a) = (self.octal(k)?, sums.pop()?);
                    self.apps(mul, &[k, a])
                }
                Word::MulR(k) => {
                    let (k, a) = (self.octal(k)?, sums.pop()?);
                    self.apps(mul, &[a, k])
                }
                Word::Fact => {
                    let &[l, r] = sums.as_slice() else {
                        return None;
                    };
                    facts.push(self.apps(le, &[l, r]));
                    sums.clear();
                    continue;
                }
            };
            sums.push(sum);
        }
        let goal = match *sums.as_slice() {
            [] => self.constant("False"),
            [l, r] => self.apps(le, &[l, r]),
            _ => return None,
        };
        let binders = std::iter::repeat_n(nat, atoms).chain(facts);
        let binders: Vec<Id> = binders.collect();
        Some(
            binders
                .into_iter()
                .rfold(goal, |t, domain| self.intern(Node::Pi(domain, t))),
        )
    }

    fn octal(&mut self, digits: &str) -> Option<Id> {
        let n = natural::<BigUint>(digits)?;
        Some(self.mk_nat(n))
    }
}

/// `Lin.ok` of the numerals `s` and `c`, in machine integers unless a number
/// is too large for them.
pub(super) fn ok(s: &str, c: &str) -> bool {
    let proved = run::<i128>(s, c).or_else(|| run::<BigInt>(s, c));
    proved.unwrap_or(false)
}

trait Integer: Num + Clone + PartialOrd + CheckedAdd + CheckedSub + CheckedMul + Euclid {}
impl Integer for i128 {}
impl Integer for BigInt {}

/// Rows of one width, one after another: `c, k0, k1, ..` says
/// `c + k0 * x0 + k1 * x1 + .. <= 0` of the atoms.
struct Rows<N> {
    width: usize,
    cells: Vec<N>,
}

impl<N: Integer> Rows<N> {
    /// Adds a row of zeros.
    fn zeros(&mut self) -> &mut [N] {
        let at = self.cells.len();
        self.cells.resize(at + self.width, N::zero());
        &mut self.cells[at..]
    }

    /// Where the row `i` starts, the newest being row 0.
    fn at(&self, i: usize) -> Option<usize> {
        let end = i.checked_add(1)?.checked_mul(self.width)?;
        self.cells.len().checked_sub(end)
    }

    /// The newest row and the one before it.
    fn last_two(&mut self) -> Option<(&mut [N], &mut [N])> {
        let at = self.at(1)?;
        let (b, a) = self.cells[at..].split_at_mut(self.width);
        Some((a, b))
    }

    fn pop(&mut self) {
        self.cells.truncate(self.cells.len() - self.width);
    }
}

/// `to[i] = f(to[i], by[i])` for each `i`, unless one is too large.
fn each<N>(to: &mut [N], by: &[N], f: impl Fn(&N, &N) -> Option<N>) -> Option<()> {
    for (to, by) in to.iter_mut().zip(by) {
        *to = f(to, by)?;
    }
    Some(())
}

/// The rows of a statement: a fact `l <= r` is `l - r <= 0`, and then the
/// denied goal is `r + 1 - l <= 0`.
fn rows<N: Integer>(s: &str) -> Option<Rows<N>> {
    let (atoms, words) = statement(s)?;
    let width = atoms + 1;
    // The sums not yet used are rows above the facts'.
    let mut rows = Rows {
        width,
        cells: vec![],
    };
    let mut sums = 0;
    for word in words {
        match word {
            Word::Num(n) => {
                rows.zeros()[0] = natural(n)?;
                sums += 1;
            }
            Word::Atom(i) => {
                rows.zeros()[1 + i] = N::one();
                sums += 1;
            }
            Word::Succ if sums > 0 => {
                let at = rows.at(0)?;
                rows.cells[at] = rows.cells[at].checked_add(&N::one())?;
            }
            Word::Add if sums > 1 => {
                let (b, a) = rows.last_two()?;
                each(a, b, N::checked_add)?;
                rows.pop();
                sums -= 1;
            }
            Word::Mul(k) | Word::MulR(k) if sums > 0 => {
                let (at, k) = (rows.at(0)?, natural::<N>(k)?);
                for cell in &mut rows.cells[at..] {
                    *cell = cell.checked_mul(&k)?;
                }
            }
            Word::Fact if sums == 2 => {
                let (r, l) = rows.last_two()?;
                each(l, r, N::checked_sub)?;
                rows.pop();
                sums = 0;
            }
            _ => return None,
        }
    }
    match sums {
        0 => {}
        2 => {
            let (r, l) = rows.last_two()?;
            r[0] = r[0].checked_add(&N::one())?;
            each(l, r, |l, r| r.checked_sub(l))?;
            rows.pop();
        }
        _ => return None,
    }
    Some(rows)
}

/// Runs the steps `c` of a proof of `s`, `sum` being the row they make. None
/// where a step is none or a number is too large.
fn run<N: Integer>(s: &str, c: &str) -> Option<bool> {
    let mut rows = rows::<N>(s)?;
    let mut sum = vec![N::zero(); rows.width];
    for (kind, rest) in words(c) {
        match (kind?, rest.as_slice()) {
            // add `k` times the row `i`
            (0, [i, k]) => {
                let (at, k) = (rows.at(index(i)?)?, natural::<N>(k)?);
                let row = &rows.cells[at..at + rows.width];
                each(&mut sum, row, |v, u| v.checked_add(&k.checked_mul(u)?))?;
            }
            // add `k` times `0 <= x` of the atom `i`
            (1, [i, k]) => {
                let cell = sum.get_mut(index(i)?.checked_add(1)?)?;
                *cell = cell.checked_sub(&natural(k)?)?;
            }
            // divide by `g`, which divides every coefficient, and round the
            // constant up
            (2, [g]) => {
                let g: N = natural(g)?;
                if g.is_zero() || sum[1..].iter().any(|k| !k.rem_euclid(&g).is_zero()) {
                    return None;
                }
                let up = !sum[0].rem_euclid(&g).is_zero();
                for cell in &mut sum {
                    *cell = cell.div_euclid(&g);
                }
                if up {
                    sum[0] = sum[0].checked_add(&N::one())?;
                }
            }
            // make the sum a row, and begin a new one
            (3, []) => {
                rows.cells.append(&mut sum);
                sum.resize(rows.width, N::zero());
            }
            _ => return None,
        }
    }
    // false for all atoms: a positive constant, and nothing negative
    Some(sum[0] > N::zero() && sum[1..].iter().all(|k| *k >= N::zero()))
}
