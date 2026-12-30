//! Study only: elimination in machine integers, and a short certificate that
//! the kernel checks itself (`Lin.native code s t h ..`).
use super::{Fact, int_part_value, numeral, spine};
use proverb_core::chapter13::Tm;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::terms::Store;

const ROWS: usize = 256;
const ATOMS: usize = 64;

pub(super) enum Stop {
    /// The facts, read so, do not show `False`.
    No,
    /// A number or a count past the limits of this trial.
    Limit,
}

#[derive(Clone, Copy)]
enum Step {
    Fact(u32),
    Atom(u32),
    Sum(u32, i128, u32, i128),
    Tight(u32, i128),
}

#[derive(Default)]
struct Reader {
    atoms: Vec<Tm>,
    /// Whether a numeral was read that the kernel must compute to see.
    odd: bool,
    /// The atoms in the order they are met, for the certificate.
    met: Vec<u32>,
}

impl Reader {
    fn atom(&mut self, t: Tm, k: i128, e: &mut Vec<i128>) -> Result<(), Stop> {
        let i = match self.atoms.iter().position(|a| *a == t) {
            Some(i) => i,
            None => {
                self.atoms.push(t);
                self.atoms.len() - 1
            }
        };
        if i >= ATOMS {
            return Err(Stop::Limit);
        }
        self.met.push(i as u32);
        if e.len() <= i {
            e.resize(i + 1, 0);
        }
        e[i] = e[i].checked_add(k).ok_or(Stop::Limit)?;
        Ok(())
    }

    fn literal(&mut self, st: &Store, t: Tm) -> Option<Result<i128, Stop>> {
        if let View::Nat { n } = st.tm_view(t) {
            return Some(st.name(n).parse().map_err(|_| Stop::Limit));
        }
        let v = numeral(st, t)?;
        self.odd = true;
        Some(v.to_string().parse().map_err(|_| Stop::Limit))
    }

    /// Adds `k * t` to the form `e`, `r`.
    fn read(&mut self, st: &Store, t: Tm, k: i128, e: &mut Vec<i128>, r: &mut i128) -> Result<(), Stop> {
        let (head, args) = match st.tm_view(t) {
            View::Nat { .. } | View::Const { .. } => match self.literal(st, t) {
                Some(v) => {
                    *r = v?.checked_mul(k).and_then(|v| r.checked_add(v)).ok_or(Stop::Limit)?;
                    return Ok(());
                }
                None => return self.atom(t, k, e),
            },
            View::App { .. } => match spine(st, t) {
                Some(s) => s,
                None => return self.atom(t, k, e),
            },
            _ => return self.atom(t, k, e),
        };
        match (head, args.as_slice()) {
            ("Nat.succ", &[a]) => {
                *r = r.checked_add(k).ok_or(Stop::Limit)?;
                self.read(st, a, k, e, r)
            }
            ("Nat.add", &[a, b]) => {
                self.read(st, a, k, e, r)?;
                self.read(st, b, k, e, r)
            }
            ("Nat.mul", &[a, b]) => {
                let (v, of) = match self.literal(st, a) {
                    Some(v) => (v?, b),
                    None => match self.literal(st, b) {
                        Some(v) => (v?, a),
                        None => return self.atom(t, k, e),
                    },
                };
                self.read(st, of, k.checked_mul(v).ok_or(Stop::Limit)?, e, r)
            }
            ("PSigma.fst" | "pow2" | "Lin.ipos" | "Lin.ineg", _) => match self.literal(st, t) {
                Some(v) => {
                    *r = v?.checked_mul(k).and_then(|v| r.checked_add(v)).ok_or(Stop::Limit)?;
                    Ok(())
                }
                None => self.atom(t, k, e),
            },
            _ => self.atom(t, k, e),
        }
    }

    /// The row `e x <= r` of `s <= t`.
    fn row(&mut self, st: &Store, s: Tm, t: Tm) -> Result<(Vec<i128>, i128), Stop> {
        let (mut e, mut r) = (vec![], 0);
        self.read(st, s, 1, &mut e, &mut r)?;
        self.read(st, t, -1, &mut e, &mut r)?;
        Ok((e, r.checked_neg().ok_or(Stop::Limit)?))
    }
}

/// `t` with each numeral that is not a literal written as one.
fn plain(st: &mut Store, t: Tm) -> Tm {
    if matches!(st.tm_view(t), View::Nat { .. }) {
        return t;
    }
    if let Some(v) = numeral(st, t) {
        return mk::nat(st, v);
    }
    let Some((head, args)) = spine(st, t) else { return t };
    if !matches!((head, args.len()), ("Nat.succ", 1) | ("Nat.add" | "Nat.mul", 2)) {
        return t;
    }
    let head = head.to_owned();
    if head == "Nat.mul" && args.iter().all(|a| numeral(st, *a).is_none()) {
        return t;
    }
    let args: Vec<Tm> = args.into_iter().map(|a| plain(st, a)).collect();
    let f = mk::c(st, &head, &[]);
    mk::apps(st, f, args)
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[derive(Clone, Copy)]
struct Row {
    at: usize,
    r: i128,
    id: u32,
}

struct Tab {
    n: usize,
    cells: Vec<i128>,
    steps: Vec<Step>,
}

impl Tab {
    fn e(&self, r: &Row) -> &[i128] {
        &self.cells[r.at..r.at + self.n]
    }
    fn step(&mut self, s: Step) -> u32 {
        self.steps.push(s);
        self.steps.len() as u32 - 1
    }
    /// The row divided by what its coefficients share, its constant rounded down.
    fn tight(&mut self, row: Row) -> Row {
        let g = self.e(&row).iter().fold(0u128, |g, v| if g == 1 { 1 } else { gcd(g, v.unsigned_abs()) });
        if g <= 1 {
            return row;
        }
        let g = g as i128;
        for v in &mut self.cells[row.at..row.at + self.n] {
            *v /= g;
        }
        let id = self.step(Step::Tight(row.id, g));
        Row { at: row.at, r: row.r.div_euclid(g), id }
    }
    fn combine(&mut self, x: &Row, ka: i128, y: &Row, kb: i128) -> Result<Row, Stop> {
        let g = gcd(ka.unsigned_abs(), kb.unsigned_abs()) as i128;
        let (ka, kb) = (ka / g, kb / g);
        let at = self.cells.len();
        for j in 0..self.n {
            let v = self.cells[x.at + j].checked_mul(ka).zip(self.cells[y.at + j].checked_mul(kb));
            let v = v.and_then(|(a, b)| a.checked_add(b)).ok_or(Stop::Limit)?;
            self.cells.push(v);
        }
        let r = x.r.checked_mul(ka).zip(y.r.checked_mul(kb));
        let r = r.and_then(|(a, b)| a.checked_add(b)).ok_or(Stop::Limit)?;
        let id = self.step(Step::Sum(x.id, ka, y.id, kb));
        Ok(self.tight(Row { at, r, id }))
    }
}

/// The same elimination as `super::search`, on machine integers.
fn search(t: &mut Tab, mut rows: Vec<Row>) -> Result<Row, Stop> {
    let n = t.n;
    let mut named = vec![0usize; n];
    loop {
        for row in &rows {
            if row.r < 0 && t.e(row).iter().all(|v| *v >= 0) {
                return Ok(*row);
            }
        }
        rows.retain(|r| t.e(r).iter().any(|v| *v != 0));
        rows.sort_by(|a, b| t.e(a).cmp(t.e(b)).then(a.r.cmp(&b.r)));
        rows.dedup_by(|b, a| t.e(a) == t.e(b));
        if rows.len() > ROWS {
            return Err(Stop::Limit);
        }
        named.fill(0);
        for row in &rows {
            for (c, v) in named.iter_mut().zip(t.e(row)) {
                *c += usize::from(*v != 0);
            }
        }
        let mut eq: Option<(usize, usize, usize)> = None;
        for (i, x) in rows.iter().enumerate() {
            let ex = t.e(x);
            let Some(j) = (0..n).filter(|&j| ex[j] == 1 || ex[j] == -1).min_by_key(|&j| named[j]) else { continue };
            if eq.is_some_and(|(.., k)| named[k] <= named[j]) {
                continue;
            }
            if let Some(k) = rows.iter().position(|y| y.r == -x.r && t.e(y).iter().zip(ex).all(|(a, b)| *a == -*b)) {
                eq = Some((i, k, j));
            }
        }
        if let Some((i, k, j)) = eq {
            let (x, y) = (rows[i], rows[k]);
            let mut next = Vec::with_capacity(rows.len());
            for (m, row) in rows.iter().enumerate() {
                if m == i || m == k {
                    continue;
                }
                let f = t.cells[row.at + j];
                if f == 0 {
                    next.push(*row);
                    continue;
                }
                let of = if (t.cells[x.at + j] > 0) != (f > 0) { x } else { y };
                next.push(t.combine(row, 1, &of, f.abs())?);
            }
            rows = next;
            continue;
        }
        let mut choice: Option<(bool, usize, usize)> = None;
        for j in 0..n {
            let (mut ups, mut downs, mut one_up, mut one_down) = (0, 0, true, true);
            for row in &rows {
                let a = t.cells[row.at + j];
                if a > 0 {
                    ups += 1;
                    one_up &= a == 1;
                } else if a < 0 {
                    downs += 1;
                    one_down &= a == -1;
                }
            }
            if ups == 0 && downs == 0 {
                continue;
            }
            let (exact, cost) = (one_up || one_down, ups * downs);
            if choice.is_none_or(|(x, c, _)| (exact && !x) || (exact == x && cost < c)) {
                choice = Some((exact, cost, j));
            }
        }
        let Some((.., j)) = choice else { return Err(Stop::No) };
        let mut next: Vec<Row> = rows.iter().filter(|r| t.cells[r.at + j] == 0).copied().collect();
        let side = |t: &Tab, up: bool| -> Vec<Row> { rows.iter().filter(|r| t.cells[r.at + j] != 0 && (t.cells[r.at + j] > 0) == up).copied().collect() };
        let (ups, downs) = (side(t, true), side(t, false));
        for u in &ups {
            for d in &downs {
                if next.len() > ROWS {
                    return Err(Stop::Limit);
                }
                let (a, b) = (t.cells[u.at + j], t.cells[d.at + j]);
                next.push(t.combine(u, -b, d, a)?);
            }
        }
        rows = next;
    }
}

/// `False` from the facts, as a certificate for the kernel.
pub(super) fn refute(st: &mut Store, facts: &[Fact]) -> Result<Tm, Stop> {
    let mut read = Reader::default();
    let mut inputs = vec![];
    let forms = {
        let _p = proverb_core::phase!("nat:read");
        let mut forms = vec![];
        for f in facts {
            if let Fact::Le(s, t, h) = *f {
                read.odd = false;
                forms.push(read.row(st, s, t)?);
                inputs.push((s, t, h, read.odd));
            }
        }
        forms
    };
    let n = read.atoms.len();
    let mut t = Tab { n, cells: Vec::with_capacity(n * (forms.len() + n) * 4), steps: vec![] };
    let last = {
        let _p = proverb_core::phase!("nat:eliminate");
        let mut rows = vec![];
        for (i, (e, r)) in forms.iter().enumerate() {
            let at = t.cells.len();
            t.cells.extend(e);
            t.cells.resize(at + n, 0);
            let id = t.step(Step::Fact(i as u32));
            rows.push(t.tight(Row { at, r: *r, id }));
        }
        for i in 0..n {
            let at = t.cells.len();
            t.cells.resize(at + n, 0);
            t.cells[at + i] = -1;
            let id = t.step(Step::Atom(i as u32));
            rows.push(Row { at, r: 0, id });
        }
        search(&mut t, rows)?
    };
    let _p = proverb_core::phase!("nat:write");
    // the steps that count, in order
    let mut used = vec![false; last.id as usize + 1];
    used[last.id as usize] = true;
    for i in (0..used.len()).rev() {
        if used[i] {
            match t.steps[i] {
                Step::Sum(x, _, y, _) => (used[x as usize], used[y as usize]) = (true, true),
                Step::Tight(x, _) => used[x as usize] = true,
                _ => {}
            }
        }
    }
    // the facts come first, in order; then the kernel numbers the rows on
    let mut number = vec![u32::MAX; used.len()];
    let mut again = Reader::default();
    let mut args = vec![];
    let mut count = 0;
    for i in 0..used.len() {
        if used[i] && let Step::Fact(f) = t.steps[i] {
            let (s, u, h, odd) = inputs[f as usize];
            let (s, u) = if odd { (plain(st, s), plain(st, u)) } else { (s, u) };
            again.row(st, s, u)?;
            args.extend([s, u, h]);
            number[i] = count;
            count += 1;
        }
    }
    let mut code = String::from("1");
    let mut put = |v: u128| {
        code.push_str(&format!("{v:o}"));
        code.push('9');
    };
    for i in 0..used.len() {
        if !used[i] {
            continue;
        }
        match t.steps[i] {
            Step::Fact(_) => continue,
            Step::Atom(a) => {
                let a = read.atoms[a as usize];
                let Some(a) = again.atoms.iter().position(|b| *b == a) else { return Err(Stop::Limit) };
                let Some(met) = again.met.iter().position(|m| *m as usize == a) else { return Err(Stop::Limit) };
                put(0);
                put(met as u128);
            }
            Step::Sum(x, k, y, m) => {
                put(1);
                put(number[x as usize].into());
                put(k as u128);
                put(number[y as usize].into());
                put(m as u128);
            }
            Step::Tight(x, g) => {
                put(2);
                put(number[x as usize].into());
                put(g as u128);
            }
        }
        number[i] = count;
        count += 1;
    }
    proverb_core::count!("n:nat_facts", args.len() / 3);
    proverb_core::count!("n:nat_steps", count as usize);
    let code = mk::nat(st, code);
    let f = mk::c(st, "Lin.native", &[]);
    Ok(mk::apps(st, f, std::iter::once(code).chain(args).collect::<Vec<_>>()))
}

#[allow(unused)]
fn unused(st: &Store, t: Tm) {
    let _ = int_part_value(st, t);
}
