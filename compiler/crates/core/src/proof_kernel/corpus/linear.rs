//! Certificates of linear arithmetic (`logic.hole.linear.certificate`): some
//! written by hand, generated ones, and the same with a digit changed.
use super::super::Kernel;
use super::{Request, Term, a, apps, b, c, eq, lam, n, pi, r, refl};
use num_bigint::BigUint;

/// A sum of natural numbers, as a program writes one.
#[derive(Clone)]
enum Sum {
    Num(BigUint),
    Atom(usize),
    Succ(Box<Sum>),
    Add(Box<Sum>, Box<Sum>),
    Mul(BigUint, Box<Sum>),
    MulR(Box<Sum>, BigUint),
}

fn num(n: impl Into<BigUint>) -> Sum {
    Sum::Num(n.into())
}
fn x(i: usize) -> Sum {
    Sum::Atom(i)
}
fn succ(a: Sum) -> Sum {
    Sum::Succ(a.into())
}
fn add(a: Sum, b: Sum) -> Sum {
    Sum::Add(a.into(), b.into())
}
fn mul(k: impl Into<BigUint>, a: Sum) -> Sum {
    Sum::Mul(k.into(), a.into())
}
fn mul_r(a: Sum, k: impl Into<BigUint>) -> Sum {
    Sum::MulR(a.into(), k.into())
}

/// Adds a word to a numeral.
fn word(digits: &mut String, numbers: &[&BigUint]) {
    let numbers: Vec<String> = numbers.iter().map(|n| n.to_str_radix(8)).collect();
    digits.push('9');
    digits.push_str(&numbers.join("8"));
}

fn words(all: &[&[u64]]) -> String {
    let mut digits = String::new();
    for w in all {
        let numbers: Vec<BigUint> = w.iter().map(|n| (*n).into()).collect();
        word(&mut digits, &numbers.iter().collect::<Vec<_>>());
    }
    digits
}

impl Sum {
    fn write(&self, digits: &mut String) {
        match self {
            Sum::Num(n) => word(digits, &[&0u32.into(), n]),
            Sum::Atom(i) => word(digits, &[&1u32.into(), &(*i).into()]),
            Sum::Succ(a) => {
                a.write(digits);
                word(digits, &[&2u32.into()]);
            }
            Sum::Add(a, b) => {
                a.write(digits);
                b.write(digits);
                word(digits, &[&3u32.into()]);
            }
            Sum::Mul(k, a) => {
                a.write(digits);
                word(digits, &[&4u32.into(), k]);
            }
            Sum::MulR(a, k) => {
                a.write(digits);
                word(digits, &[&5u32.into(), k]);
            }
        }
    }

    /// The sum under `binders`, the atoms the outermost.
    fn term(&self, binders: usize) -> Term {
        match self {
            Sum::Num(v) => n(v),
            Sum::Atom(i) => b((binders - 1 - i) as u32),
            Sum::Succ(s) => a(c("Nat.succ"), s.term(binders)),
            Sum::Add(s, t) => apps(c("Nat.add"), [s.term(binders), t.term(binders)]),
            Sum::Mul(k, s) => apps(c("Nat.mul"), [n(k), s.term(binders)]),
            Sum::MulR(s, k) => apps(c("Nat.mul"), [s.term(binders), n(k)]),
        }
    }
}

#[derive(Clone)]
struct Statement {
    atoms: usize,
    facts: Vec<(Sum, Sum)>,
    goal: Option<(Sum, Sum)>,
}

impl Statement {
    fn digits(&self) -> String {
        let mut digits = words(&[&[self.atoms as u64]]);
        for (l, r) in &self.facts {
            l.write(&mut digits);
            r.write(&mut digits);
            digits.push_str("96");
        }
        if let Some((l, r)) = &self.goal {
            l.write(&mut digits);
            r.write(&mut digits);
        }
        digits
    }

    fn term(&self) -> Term {
        let le = |(l, r): &(Sum, Sum), facts: usize| {
            let binders = self.atoms + facts;
            apps(c("Nat.le"), [l.term(binders), r.term(binders)])
        };
        let goal = match &self.goal {
            Some(goal) => le(goal, self.facts.len()),
            None => c("False"),
        };
        let facts = self.facts.iter().enumerate().rev();
        let under = facts.fold(goal, |t, (i, fact)| pi(le(fact, i), t));
        (0..self.atoms).fold(under, |t, _| pi(c("Nat"), t))
    }
}

fn proof(s: &str, steps: &str) -> Term {
    let yes = refl(c("Bool"), c("Bool.true"));
    apps(c("Lin.holds"), [n(s), n(steps), yes])
}

/// That the steps prove the statement as the program writes it.
fn request(s: &Statement, steps: &str) -> Request {
    r(proof(&s.digits(), steps), s.term())
}

/// Whether the steps prove the statement: `verdict`.
fn ok(s: &str, steps: &str, verdict: &str) -> Request {
    let value = apps(c("Lin.ok"), [n(s), n(steps)]);
    r(
        refl(c("Bool"), c(verdict)),
        eq(c("Bool"), value, c(verdict)),
    )
}

/// That the statement says `p`.
fn says(s: &str, p: Term) -> Request {
    r(lam(a(c("Lin.Holds"), n(s)), b(0)), pi(p.clone(), p))
}

fn next(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(2862933555777941757)
        .wrapping_add(3037000493);
    *seed >> 32
}

fn random_sum(seed: &mut u64, atoms: usize, depth: usize) -> Sum {
    let choice = next(seed) % if depth == 0 { 3 } else { 8 };
    let k = match next(seed) % 16 {
        0 => u64::MAX,
        _ => next(seed) % 9,
    };
    let mut part = || Box::new(random_sum(seed, atoms, depth.saturating_sub(1)));
    match choice {
        0 => num(k),
        1 | 2 => x(k as usize % atoms),
        3 => Sum::Succ(part()),
        4 => Sum::Mul(k.into(), part()),
        5 => Sum::MulR(part(), k.into()),
        _ => Sum::Add(part(), part()),
    }
}

/// Facts `g * l <= r * g + e` with `e < g`, a goal that a sum of multiples of
/// each `l <= r` gives, and the steps. Only rounding gives `l <= r`.
fn generated(seed: &mut u64) -> (Statement, String) {
    let atoms = 1 + next(seed) as usize % 5;
    let count = next(seed) as usize % 5;
    let g = 1 + next(seed) % 4;
    let (mut left, mut right) = (num(next(seed) % 3), num(next(seed) % 3));
    // the goal's slack over the sum of the facts
    let slack = next(seed) % 3;
    let (mut facts, mut steps, mut sum) = (vec![], vec![], vec![[0, 0, 1]]);
    right = add(add(left.clone(), num(slack)), right);
    for _ in 0..count {
        let (l, r) = (random_sum(seed, atoms, 2), random_sum(seed, atoms, 2));
        let k = next(seed) % 4;
        left = add(left, mul(k, l.clone()));
        right = add(right, mul(k, r.clone()));
        let e = num(next(seed) % g);
        facts.push((mul(g, l), add(mul_r(r, g), e)));
        // The denied goal is the newest row, the last fact the one before
        // it, and each rounded fact comes on top.
        steps.push(words(&[&[0, count as u64, 1], &[2, g], &[3]]));
        sum = sum.iter().map(|[op, i, k]| [*op, i + 1, *k]).collect();
        sum.push([0, 0, k]);
    }
    steps.extend(sum.iter().map(|w| words(&[w])));
    let goal = Some((left, right));
    (Statement { atoms, facts, goal }, steps.concat())
}

pub(super) fn requests(count: usize) -> Vec<(String, Request, bool)> {
    let mut out: Vec<(String, Request, bool)> = vec![];
    let mut add_case = |name: &str, s: &Statement, steps: &[&[u64]], accept| {
        out.push((name.into(), request(s, &words(steps)), accept));
    };
    let of = |atoms, facts: &[(Sum, Sum)], goal| Statement {
        atoms,
        facts: facts.to_vec(),
        goal,
    };
    let below = of(
        2,
        &[(succ(x(0)), x(1)), (x(1), num(u64::MAX))],
        Some((add(x(0), num(1u32)), num(u64::MAX))),
    );
    add_case(
        "a certificate",
        &below,
        &[&[0, 0, 1], &[0, 1, 1], &[0, 2, 1]],
        true,
    );
    add_case(
        "a certificate without a fact",
        &below,
        &[&[0, 0, 1], &[0, 2, 1]],
        false,
    );
    add_case(
        "a certificate with a wrong multiple",
        &below,
        &[&[0, 0, 1], &[0, 1, 2], &[0, 2, 1]],
        false,
    );
    add_case(
        "a certificate with a row that is not there",
        &below,
        &[&[0, 0, 1], &[0, 1, 1], &[0, 2, 1], &[0, 3, 0]],
        false,
    );
    add_case(
        "a certificate with an unknown step",
        &below,
        &[&[0, 0, 1], &[0, 1, 1], &[0, 2, 1], &[4]],
        false,
    );
    add_case("a certificate of nothing", &below, &[], false);
    // 2 * x <= 5 and 5 <= x * 2
    let odd = of(
        1,
        &[(mul(2u32, x(0)), num(5u32)), (num(5u32), mul_r(x(0), 2u32))],
        None,
    );
    let rounded: [&[u64]; 7] = [
        &[0, 1, 1],
        &[2, 2],
        &[3],
        &[0, 1, 1],
        &[2, 2],
        &[3],
        &[0, 0, 1],
    ];
    add_case(
        "a certificate that rounds",
        &odd,
        &[&rounded[..], &[&[0, 1, 1]]].concat(),
        true,
    );
    add_case(
        "a certificate that should round",
        &odd,
        &[&[0, 0, 1], &[0, 1, 1]],
        false,
    );
    add_case(
        "a certificate that divides by zero",
        &odd,
        &[&[0, 0, 1], &[2, 0]],
        false,
    );
    add_case(
        "a certificate that divides what it cannot",
        &odd,
        &[&[0, 0, 1], &[2, 3]],
        false,
    );
    // x + 1 <= 0
    let least = of(1, &[(succ(x(0)), num(0u32))], None);
    add_case(
        "a certificate with a natural number",
        &least,
        &[&[0, 0, 1]],
        true,
    );
    add_case(
        "a certificate with a natural number taken off",
        &least,
        &[&[0, 0, 1], &[1, 0, 1]],
        true,
    );
    add_case(
        "a certificate with a negative number",
        &least,
        &[&[0, 0, 1], &[1, 0, 2]],
        false,
    );
    add_case(
        "a certificate with an atom that is not there",
        &least,
        &[&[0, 0, 1], &[1, 1, 0]],
        false,
    );
    // Two facts beyond every machine integer.
    let huge: BigUint = BigUint::from(1u32) << 200;
    let large = of(
        1,
        &[
            (mul(huge.clone(), x(0)), num(huge.clone())),
            (num(2u32), x(0)),
        ],
        None,
    );
    let mut steps = words(&[&[0, 1, 1]]);
    word(&mut steps, &[&0u32.into(), &0u32.into(), &huge]);
    out.push((
        "a certificate of large numbers".into(),
        request(&large, &steps),
        true,
    ));
    let digits = below.digits();
    // Numerals that write no statement, and what one says is as written.
    for (name, s) in [
        ("zero", "0"),
        ("no words", "17"),
        ("an unknown word", "91997"),
        ("one sum left", "919180"),
        ("a sum of one", "919180993"),
        ("a fact of one", "91918096"),
        ("a fact after a sum", "919180918091809697"),
        ("an atom past the last", "919181918096"),
        ("more atoms than words", "9391809180"),
    ] {
        out.push((format!("not a statement: {name}"), says(s, c("True")), true));
        out.push((
            format!("no proof of what is not a statement: {name}"),
            ok(s, "0", "Bool.false"),
            true,
        ));
    }
    out.push((
        "a statement is its text".into(),
        says(&digits, below.term()),
        true,
    ));
    out.push((
        "a statement is no other".into(),
        says(&digits, least.term()),
        false,
    ));
    // Digits before the first word are none of it, and an empty number is 0.
    out.push((
        "a statement after other digits".into(),
        says(&format!("17{digits}"), below.term()),
        true,
    ));
    let none = of(0, &[(num(0u32), num(0u32))], None);
    out.push(("empty numbers".into(), says("989896", none.term()), false));
    out.push((
        "empty numbers of a sum".into(),
        says("90989896", none.term()),
        true,
    ));
    let mut seed = 0x51c64e6du64;
    for i in 0..count {
        let (s, steps) = generated(&mut seed);
        out.push((
            format!("generated certificate {i}"),
            request(&s, &steps),
            true,
        ));
    }
    out
}

/// Generated certificates with some digits changed, taken out or put in:
/// whether the steps check, and what the statement says to the Rust kernel.
pub fn damaged(count: usize) -> Vec<(String, Request)> {
    let mut seed = 0x7f4a7c15u64;
    let damage = |digits: &str, seed: &mut u64| {
        let mut digits = digits.as_bytes().to_vec();
        for _ in 0..=next(seed) % 3 {
            let at = 1 + next(seed) as usize % (digits.len() - 1);
            let digit = b'0' + (next(seed) % 10) as u8;
            match next(seed) % 4 {
                0 if digits.len() > 2 => drop(digits.remove(at)),
                1 => digits.insert(at, digit),
                _ => digits[at] = digit,
            }
        }
        String::from_utf8(digits).expect("digits")
    };
    (0..count)
        .map(|i| {
            let (s, steps) = generated(&mut seed);
            let digits = s.digits();
            let request = match i % 4 {
                0 | 1 => ok(&digits, &damage(&steps, &mut seed), "Bool.true"),
                2 => ok(&damage(&digits, &mut seed), &steps, "Bool.true"),
                _ => {
                    let digits = damage(&digits, &mut seed);
                    let mut kernel = Kernel::default();
                    let read = kernel.linear_statement(&digits);
                    says(&digits, kernel.output(read))
                }
            };
            (format!("damaged certificate {i}"), request)
        })
        .collect()
}
