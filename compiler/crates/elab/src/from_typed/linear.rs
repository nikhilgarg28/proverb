//! The `linear` procedure of the hole search (`logic.hole.linear`, RFC
//! 0047): a comparison over `Nat` or `Int` from the comparisons in scope,
//! by linear arithmetic over the integers. An `Int` `x` is read as two
//! `Nat` atoms, `x = pos x - neg x` (`Lin.ipos`, `Lin.ineg`): its
//! comparisons become comparisons of sums of parts, and a compound `Int`
//! term brings the equations of its parts in terms of its operands'.
//!
//! The goal's negation and the facts reached from its atoms are read as
//! rows `Σ e_j x_j <= r` over atoms `x_j`; `!=` facts and `Nat` `a - b`
//! atoms split the problem into cases; each case is refuted by omega's
//! equality step and Fourier–Motzkin elimination with gcd tightening, no
//! shadows. The proof is a certificate over the prelude's `Lin.*` lemmas
//! (`logic.hole.linear.certificate`): every row is `Lin.eval env c n + a <=
//! Lin.eval env d n + b`, restated, scaled, summed and tightened by lemmas
//! whose side conditions are numeral deciders, and the last row is refuted
//! by `Lin.farkas`. When no tightening contributes to the contradiction,
//! a balanced weighted sum can skip intermediate restatements.
//! When a chain of comparisons suffices, the same successful search can
//! instead be witnessed by transitivity alone.
//! The search is untrusted: the proof is checked before
//! it is proposed, and again where the hole stands.

mod plan;
pub use plan::{PlanStore, Plans};

mod derivation;
mod direct;

use super::binding;
use derivation::{Derivation, Step};
use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::apps;
use proverb_core::proof_kernel::{Inductive, Term};
use proverb_store::terms::Store;

/// The caps (`logic.hole.linear.facts`, `.split`, `.method`): set well
/// above what ordinary code needs.
const FACTS: usize = 32;
const ATOMS: usize = 32;
const SPLITS: usize = 3;
const ROWS: usize = 256;
/// The largest coefficient or constant, in bits: well above the 129 that
/// `u128` and `i128` bounds need.
const BITS: u64 = 512;

/// Coefficients and constants: integers of any size, under [`BITS`].
type Z = BigInt;

/// Why `linear` stopped without a proof (`logic.hole.linear.fail`), the
/// first that applies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum GaveUp {
    /// A cap was reached: which, and its value.
    Cap(&'static str, usize),
    /// Products, quotients or remainders of non-numeral terms were read as
    /// atoms.
    NonLinear(Vec<c::TmTree>),
    /// An elimination was inexact: refuting the case would need integer
    /// case splits.
    Inexact,
    /// Every elimination was exact: the facts do not imply the goal.
    NotImplied,
}

impl GaveUp {
    /// Why `linear` stopped, in the program's words, and what to do
    /// (`logic.hole.linear.fail`).
    pub(super) fn reason(&self) -> String {
        let why = match self {
            GaveUp::Cap(name, value) => {
                format!("`linear` stopped at its limit of {value} {name}")
            }
            GaveUp::NonLinear(terms) => format!(
                "`linear` read {} product{}, quotient{} or remainder{} of non-numeral terms as unknowns",
                terms.len(),
                if terms.len() == 1 { "" } else { "s" },
                if terms.len() == 1 { "" } else { "s" },
                if terms.len() == 1 { "" } else { "s" },
            ),
            GaveUp::Inexact => {
                "`linear` would need to split on integer cases, which it does not do".to_owned()
            }
            GaveUp::NotImplied => "the facts in scope do not imply it".to_owned(),
        };
        format!("{why}; state the step with `by` or as a named fact")
    }
}

fn konst(name: &str) -> c::TmTree {
    c::tree::c(name, &[])
}

fn nat_ty() -> c::TmTree {
    konst("Nat")
}

fn num(n: impl ToString) -> c::TmTree {
    c::TmTree::Nat { n: n.to_string() }
}

fn var(x: &str) -> c::TmTree {
    c::TmTree::Var { x: x.to_string() }
}

fn le(a: c::TmTree, b: c::TmTree) -> c::TmTree {
    apps(konst("Nat.le"), [a, b])
}

fn succ(a: c::TmTree) -> c::TmTree {
    apps(konst("Nat.succ"), [a])
}

fn false_ty() -> c::TmTree {
    konst("False")
}

/// `Eq.refl.{1} Bool b`: a decider's verdict, checked by computing.
fn decided(b: bool) -> c::TmTree {
    apps(
        c::tree::c("Eq.refl", &[1]),
        [
            c::tree::bool_ty(),
            konst(if b { "Bool.true" } else { "Bool.false" }),
        ],
    )
}

fn refl_nat(x: c::TmTree) -> c::TmTree {
    apps(c::tree::c("Eq.refl", &[1]), [nat_ty(), x])
}

/// The head constant of `t` and its arguments.
fn spine(t: &c::TmTree) -> Option<(&str, Vec<&c::TmTree>)> {
    let mut args = Vec::new();
    let mut f = t;
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::TmTree::Const { name, .. } => Some((name, args)),
        _ => None,
    }
}

/// The value of a numeral: a literal, or the value of an integer
/// constant's snapshot, `PSigma.fst (PSigma.mk n p)`, which is `n` by a
/// projection of a constructor (the kernel converts the two).
fn numeral(t: &c::TmTree) -> Option<Z> {
    match t {
        c::TmTree::Nat { n } => n.parse().ok(),
        c::TmTree::Const { name, .. } if name == "Nat.zero" => Some(Z::zero()),
        _ => match spine(t)? {
            ("PSigma.fst", args) if args.len() == 3 => match spine(args[2])? {
                ("PSigma.mk", inner) if inner.len() == 4 => numeral(inner[2]),
                _ => None,
            },
            ("Nat.succ", args) if args.len() == 1 => Some(numeral(args[0])? + 1),
            // a power of two at a numeral, as Core states a shift by a
            // constant count: the kernel computes it
            ("pow2", args) if args.len() == 1 => {
                let e = u32::try_from(numeral(args[0])?).ok()?;
                (u64::from(e) <= BITS).then(|| num_traits::Pow::pow(Z::from(2), e))
            }
            ("Lin.ipos" | "Lin.ineg", _) => numeral(&int_part_value(t)?),
            _ => None,
        },
    }
}

fn is_nat(t: &c::TmTree) -> bool {
    matches!(t, c::TmTree::Const { name, levels } if name == "Nat" && levels.is_empty())
}

fn is_int(t: &c::TmTree) -> bool {
    matches!(t, c::TmTree::Const { name, levels } if name == "Int" && levels.is_empty())
}

fn add(a: c::TmTree, b: c::TmTree) -> c::TmTree {
    apps(konst("Nat.add"), [a, b])
}

/// An `Int` `x` as two naturals, `x = pos - neg`: `Lin.ipos x` and
/// `Lin.ineg x`. They stay as written, so that every statement is the
/// lemmas' own: a part of a constructor or an integer constant's snapshot is
/// read as its value ([`numeral`], [`int_part_value`]), never rewritten.
fn int_parts(x: &c::TmTree) -> (c::TmTree, c::TmTree) {
    (
        apps(konst("Lin.ipos"), [x.clone()]),
        apps(konst("Lin.ineg"), [x.clone()]),
    )
}

/// `x` itself, or the value of an integer constant's snapshot
/// `PSigma.fst (PSigma.mk x p)`.
fn int_value(x: &c::TmTree) -> &c::TmTree {
    match spine(x) {
        Some(("PSigma.fst", args))
            if args.len() == 3
                && is_int(args[0])
                && let Some(("PSigma.mk", inner)) = spine(args[2])
                && inner.len() == 4 =>
        {
            int_value(inner[2])
        }
        _ => x,
    }
}

/// A part of an `Int` constructor, `Lin.ipos (Int.ofNat a)` and the rest:
/// the natural it is, which the kernel reaches by computing.
fn int_part_value(t: &c::TmTree) -> Option<c::TmTree> {
    let (part, args) = spine(t)?;
    let [x] = args.as_slice() else {
        return None;
    };
    let (ctor, inner) = spine(int_value(x))?;
    let [a] = inner.as_slice() else {
        return None;
    };
    match (part, ctor) {
        ("Lin.ipos", "Int.ofNat") => Some((*a).clone()),
        ("Lin.ipos", "Int.negSucc") | ("Lin.ineg", "Int.ofNat") => Some(num(0)),
        ("Lin.ineg", "Int.negSucc") => Some(succ((*a).clone())),
        _ => None,
    }
}

/// `pos a + neg b` and `pos b + neg a`: `a <= b` on `Int` is the first at
/// most the second on `Nat` (`Lin.le_pn`), and so on for `<` and `=`.
fn int_sides(a: &c::TmTree, b: &c::TmTree) -> (c::TmTree, c::TmTree) {
    let ((pa, na), (pb, nb)) = (int_parts(a), int_parts(b));
    (add(pa, nb), add(pb, na))
}

/// An equation `s = t` on `Nat` as its two `<=` facts.
fn eq_facts(s: c::TmTree, t: c::TmTree, e: c::TmTree, out: &mut Vec<Fact>) {
    out.push(Fact::Le(
        s.clone(),
        t.clone(),
        apps(konst("Nat.le_of_eq'"), [s.clone(), t.clone(), e.clone()]),
    ));
    out.push(Fact::Le(
        t.clone(),
        s.clone(),
        apps(konst("Nat.ge_of_eq'"), [s, t, e]),
    ));
}

/// `fun j : Nat => if j == i0 then v0 else if .. else default`, by
/// `Bool.rec` on `Nat.beq`: the atoms (`env`) or coefficients of a row.
fn table(entries: &[(usize, c::TmTree)], default: c::TmTree) -> c::TmTree {
    let motive = c::TmTree::Lam {
        domain: Box::new(c::tree::bool_ty()),
        body: Box::new(nat_ty()),
    };
    let mut body = default;
    for (i, v) in entries.iter().rev() {
        let test = apps(konst("Nat.beq"), [c::TmTree::Bound { i: 0 }, num(i)]);
        body = apps(
            c::tree::c("Bool.rec", &[1]),
            [motive.clone(), body, v.clone(), test],
        );
    }
    c::TmTree::Lam {
        domain: Box::new(nat_ty()),
        body: Box::new(body),
    }
}

/// A term of `Nat` as a linear form: numerals, atoms, sums, `Nat.succ`
/// and products with a numeral side.
#[derive(Clone, Debug)]
enum Expr {
    Lit(c::TmTree, Z),
    Atom(c::TmTree, usize),
    Succ(c::TmTree, Box<Expr>),
    Add(c::TmTree, c::TmTree, Box<Expr>, Box<Expr>),
    /// `k * t`, or `t * k` when `right`.
    Mul(c::TmTree, Z, c::TmTree, Box<Expr>, bool),
}

/// The atoms read so far, and the non-linear terms read as atoms.
#[derive(Default)]
struct Atoms {
    terms: Vec<c::TmTree>,
    nonlinear: Vec<c::TmTree>,
    /// The numerals written as terms other than literals.
    numerals: Vec<c::TmTree>,
}

impl Atoms {
    fn index(&mut self, t: &c::TmTree) -> Result<usize, GaveUp> {
        if let Some(i) = self.terms.iter().position(|a| a == t) {
            return Ok(i);
        }
        if self.terms.len() >= ATOMS {
            return Err(GaveUp::Cap("atoms", ATOMS));
        }
        self.terms.push(t.clone());
        Ok(self.terms.len() - 1)
    }

    fn read(&mut self, t: &c::TmTree) -> Result<Expr, GaveUp> {
        if let Some(v) = numeral(t) {
            if !matches!(t, c::TmTree::Nat { .. } | c::TmTree::Const { .. })
                && !self.numerals.contains(t)
            {
                self.numerals.push(t.clone());
            }
            return Ok(Expr::Lit(t.clone(), v));
        }
        match spine(t) {
            Some(("Nat.succ", args)) if args.len() == 1 => {
                Ok(Expr::Succ(args[0].clone(), Box::new(self.read(args[0])?)))
            }
            Some(("Nat.add", args)) if args.len() == 2 => Ok(Expr::Add(
                args[0].clone(),
                args[1].clone(),
                Box::new(self.read(args[0])?),
                Box::new(self.read(args[1])?),
            )),
            Some(("Nat.mul", args)) if args.len() == 2 => {
                if let Some(k) = numeral(args[0]) {
                    let e = self.read(args[1])?;
                    Ok(Expr::Mul(
                        args[0].clone(),
                        k,
                        args[1].clone(),
                        Box::new(e),
                        false,
                    ))
                } else if let Some(k) = numeral(args[1]) {
                    let e = self.read(args[0])?;
                    Ok(Expr::Mul(
                        args[1].clone(),
                        k,
                        args[0].clone(),
                        Box::new(e),
                        true,
                    ))
                } else {
                    self.nonlinear(t)
                }
            }
            Some(("Nat.div" | "Nat.mod", _)) => self.nonlinear(t),
            _ => Ok(Expr::Atom(t.clone(), self.index(t)?)),
        }
    }

    fn nonlinear(&mut self, t: &c::TmTree) -> Result<Expr, GaveUp> {
        if !self.nonlinear.contains(t) {
            self.nonlinear.push(t.clone());
        }
        Ok(Expr::Atom(t.clone(), self.index(t)?))
    }
}

/// An expression's form: coefficients by atom and a constant.
fn form(e: &Expr, n: usize) -> Option<(Vec<Z>, Z)> {
    let (c, k) = match e {
        Expr::Lit(_, v) => (vec![Z::zero(); n], v.clone()),
        Expr::Atom(_, i) => {
            let mut c = vec![Z::zero(); n];
            c[*i] = Z::one();
            (c, Z::zero())
        }
        Expr::Succ(_, a) => {
            let (c, k) = form(a, n)?;
            (c, k + 1)
        }
        Expr::Add(_, _, a, b) => {
            let ((c, k), (d, m)) = (form(a, n)?, form(b, n)?);
            (c.into_iter().zip(d).map(|(x, y)| x + y).collect(), k + m)
        }
        Expr::Mul(_, v, _, a, _) => {
            let (c, k) = form(a, n)?;
            (c.into_iter().map(|x| x * v).collect(), k * v)
        }
    };
    fits(&c, &k).then_some((c, k))
}

/// Every coefficient and the constant are under the cap.
fn fits(e: &[Z], r: &Z) -> bool {
    e.iter().chain([r]).all(|v| v.bits() <= BITS)
}

/// An inequality `Σ e_j x_j <= r` and its index in the derivation.
#[derive(Clone, Debug)]
struct Row {
    e: Vec<Z>,
    r: Z,
    id: usize,
}

/// A fact of the problem, as the search reads it.
#[derive(Clone)]
enum Fact {
    /// `s <= t` and its proof.
    Le(c::TmTree, c::TmTree, c::TmTree),
    /// `!(s = t)` and its proof: a split.
    Ne(c::TmTree, c::TmTree, c::TmTree),
}

/// A source inequality together with the two expressions read by the solver.
struct Input {
    left_expr: Expr,
    right_expr: Expr,
    lhs: c::TmTree,
    rhs: c::TmTree,
    proof: c::TmTree,
}

/// Proof of `eval c + a <= eval d + b` and the four terms [c, a, d, b].
struct Certificate<T = c::TmTree>(T, [T; 4]);

/// Only application differs between the two representations. Keep the
/// signatures of the arithmetic lemmas in one place.
trait Apply<T> {
    fn call<const N: usize>(&mut self, name: &str, args: [T; N]) -> T;
}

struct Trees;
impl Apply<c::TmTree> for Trees {
    fn call<const N: usize>(&mut self, name: &str, args: [c::TmTree; N]) -> c::TmTree {
        apps(konst(name), args)
    }
}

impl Apply<c::Tm> for Store {
    fn call<const N: usize>(&mut self, name: &str, args: [c::Tm; N]) -> c::Tm {
        let f = c::terms::mk::c(self, name, &[]);
        c::terms::mk::apps(self, f, args)
    }
}

impl<T: Clone> Certificate<T> {
    fn scale(self, out: &mut impl Apply<T>, env: T, n: T, k: T) -> Self {
        let Self(h, [c, a, d, b]) = self;
        let proof = out.call(
            "Lin.scale_le",
            [
                env,
                n,
                k.clone(),
                c.clone(),
                a.clone(),
                d.clone(),
                b.clone(),
                h,
            ],
        );
        Self(
            proof,
            [
                out.call("Lin.scale", [k.clone(), c]),
                out.call("Nat.mul", [k.clone(), a]),
                out.call("Lin.scale", [k.clone(), d]),
                out.call("Nat.mul", [k, b]),
            ],
        )
    }

    fn plus(self, out: &mut impl Apply<T>, env: T, n: T, other: Self) -> Self {
        let Self(px, [c, a, d, b]) = self;
        let Self(py, [c2, a2, d2, b2]) = other;
        let proof = out.call(
            "Lin.sum",
            [
                env,
                n,
                c.clone(),
                a.clone(),
                d.clone(),
                b.clone(),
                c2.clone(),
                a2.clone(),
                d2.clone(),
                b2.clone(),
                px,
                py,
            ],
        );
        Self(
            proof,
            [
                out.call("Lin.add", [c, c2]),
                out.call("Nat.add", [a, a2]),
                out.call("Lin.add", [d, d2]),
                out.call("Nat.add", [b, b2]),
            ],
        )
    }

    fn contradiction(self, out: &mut impl Apply<T>, env: T, n: T, yes: T) -> T {
        let Self(h, [c, a, d, b]) = self;
        out.call("Lin.farkas", [env, n, c, a, d, b, yes.clone(), yes, h])
    }
}

/// The canonical encoding names each intermediate row. The compact
/// encoding proves the final inequality directly, leaving rows empty.
struct Proof<'a> {
    env: c::TmTree,
    n: usize,
    rows: Vec<(c::TmTree, c::TmTree)>,
    prefix: &'a str,
}

impl Proof<'_> {
    fn name(&self, id: usize) -> String {
        format!("{}r{id}", self.prefix)
    }

    fn eval(&self, c: &c::TmTree) -> c::TmTree {
        apps(
            konst("Lin.eval"),
            [self.env.clone(), c.clone(), num(self.n)],
        )
    }

    fn side(&self, c: &c::TmTree, a: &c::TmTree) -> c::TmTree {
        apps(konst("Nat.add"), [self.eval(c), a.clone()])
    }

    /// `t = Lin.eval env c n + a`: the coefficient and constant terms,
    /// and the proof, by the normal-form lemmas.
    fn nf(&self, e: &Expr) -> (c::TmTree, c::TmTree, c::TmTree) {
        let (env, n) = (self.env.clone(), num(self.n));
        match e {
            Expr::Lit(t, _) => (
                konst("Lin.zero"),
                t.clone(),
                apps(konst("Lin.nf_lit"), [env, n, t.clone()]),
            ),
            Expr::Atom(t, i) => (
                apps(konst("Lin.unit"), [num(i)]),
                num(0),
                apps(
                    konst("Lin.nf_atom"),
                    [
                        env,
                        n,
                        num(i),
                        t.clone(),
                        decided(true),
                        refl_nat(t.clone()),
                    ],
                ),
            ),
            Expr::Succ(t, a) => {
                let (c, k, h) = self.nf(a);
                (
                    c.clone(),
                    succ(k.clone()),
                    apps(konst("Lin.nf_succ"), [env, n, t.clone(), c, k, h]),
                )
            }
            Expr::Add(t1, t2, a, b) => {
                let (c1, k1, h1) = self.nf(a);
                let (c2, k2, h2) = self.nf(b);
                (
                    apps(konst("Lin.add"), [c1.clone(), c2.clone()]),
                    apps(konst("Nat.add"), [k1.clone(), k2.clone()]),
                    apps(
                        konst("Lin.nf_add"),
                        [env, n, t1.clone(), c1, k1, t2.clone(), c2, k2, h1, h2],
                    ),
                )
            }
            Expr::Mul(k, _, t, a, right) => {
                let (c, m, h) = self.nf(a);
                let lemma = if *right { "Lin.nf_mul_r" } else { "Lin.nf_mul" };
                let args = if *right {
                    [env, n, t.clone(), k.clone(), c.clone(), m.clone(), h]
                } else {
                    [env, n, k.clone(), t.clone(), c.clone(), m.clone(), h]
                };
                (
                    apps(konst("Lin.scale"), [k.clone(), c]),
                    apps(konst("Nat.mul"), [k.clone(), m]),
                    apps(konst(lemma), args),
                )
            }
        }
    }

    /// The canonical coefficient terms and constants of `e`, `r`:
    /// `Σ c x + a <= Σ d x + b` with `c`, `d` the positive and negative
    /// parts of `e` and `b - a = r`.
    fn canonical(e: &[Z], r: &Z) -> (c::TmTree, c::TmTree, c::TmTree, c::TmTree) {
        let part = |pos: bool| {
            let entries: Vec<(usize, c::TmTree)> = e
                .iter()
                .enumerate()
                .filter(|(_, v)| {
                    if pos {
                        v.is_positive()
                    } else {
                        v.is_negative()
                    }
                })
                .map(|(j, v)| (j, num(v.abs())))
                .collect();
            table(&entries, num(0))
        };
        let (a, b) = if r.is_negative() {
            (num(r.abs()), num(0))
        } else {
            (num(0), num(r))
        };
        (part(true), a, part(false), b)
    }

    fn row_ty(&self, c: &c::TmTree, a: &c::TmTree, d: &c::TmTree, b: &c::TmTree) -> c::TmTree {
        le(self.side(c, a), self.side(d, b))
    }

    /// Give the inequality its canonical coefficients and constant by `Lin.restate`.
    fn restate(&mut self, Certificate(proof, [c, a, d, b]): Certificate, row: &Row) {
        let [c2, a2, d2, b2] = Self::terms(row);
        let value = apps(
            konst("Lin.restate"),
            [
                self.env.clone(),
                num(self.n),
                c,
                a,
                d,
                b,
                c2.clone(),
                a2.clone(),
                d2.clone(),
                b2.clone(),
                decided(true),
                decided(true),
                proof,
            ],
        );
        self.rows.push((self.row_ty(&c2, &a2, &d2, &b2), value));
    }

    fn fact(&self, input: &Input) -> Certificate {
        let (c, a, hl) = self.nf(&input.left_expr);
        let (d, b, hr) = self.nf(&input.right_expr);
        let proof = apps(
            konst("Lin.le_nf"),
            [
                self.env.clone(),
                num(self.n),
                input.lhs.clone(),
                input.rhs.clone(),
                c.clone(),
                a.clone(),
                d.clone(),
                b.clone(),
                hl,
                hr,
                input.proof.clone(),
            ],
        );
        Certificate(proof, [c, a, d, b])
    }

    /// The canonical statement terms of a row.
    fn terms(row: &Row) -> [c::TmTree; 4] {
        let (c, a, d, b) = Self::canonical(&row.e, &row.r);
        [c, a, d, b]
    }

    fn named(&self, row: &Row) -> Certificate {
        Certificate(var(&self.name(row.id)), Self::terms(row))
    }

    fn scaled(&self, term: Certificate, k: &Z) -> Certificate {
        if k.is_one() {
            return term;
        }
        term.scale(&mut Trees, self.env.clone(), num(self.n), num(k))
    }

    fn sum(&self, x: Certificate, y: Certificate) -> Certificate {
        x.plus(&mut Trees, self.env.clone(), num(self.n), y)
    }

    /// A row with coefficients sharing a factor `g > 1`, divided by it,
    /// its constant rounded down (`Lin.tighten`).
    fn tighten(&mut self, row: &Row, g: &Z, divided: &Row) {
        let [c, a, d, b] = Self::terms(row);
        let [c2, p, d2, q] = Self::terms(divided);
        let value = apps(
            konst("Lin.tighten"),
            [
                self.env.clone(),
                num(self.n),
                num(g),
                c,
                a,
                d,
                b,
                c2.clone(),
                d2.clone(),
                p.clone(),
                q.clone(),
                decided(true),
                decided(true),
                decided(false),
                var(&self.name(row.id)),
            ],
        );
        self.rows.push((self.row_ty(&c2, &p, &d2, &q), value));
    }

    /// `False` from a row with no negative coefficient and `r < 0`.
    fn farkas(&self, cert: Certificate) -> c::TmTree {
        cert.contradiction(&mut Trees, self.env.clone(), num(self.n), decided(true))
    }

    /// Each sum mentions the coefficient terms of both children. Halving
    /// the slice keeps their nesting logarithmic even for a long chain.
    fn balanced(&self, inputs: &[Input], terms: &[(usize, Z)]) -> Certificate {
        debug_assert!(!terms.is_empty());
        if let [(i, weight)] = terms {
            return self.scaled(self.fact(&inputs[*i]), weight);
        }
        let (left, right) = terms.split_at(terms.len() / 2);
        self.sum(self.balanced(inputs, left), self.balanced(inputs, right))
    }

    /// Recreate the original let-bound proof when the derivation uses a
    /// cut or the combined multipliers exceed the compact encoding's budget.
    fn canonical_proof(
        mut self,
        inputs: &[Input],
        plan: &Derivation,
        last: &Row,
    ) -> Option<c::TmTree> {
        for (row, step) in &plan.steps[..=last.id] {
            debug_assert_eq!(row.id, self.rows.len());
            match step {
                Step::Input { .. } => self.restate(self.fact(&inputs[row.id]), row),
                Step::Sum { left, right } => {
                    let part =
                        |(id, k): &(usize, Z)| self.scaled(self.named(&plan.steps[*id].0), k);
                    self.restate(self.sum(part(left), part(right)), row);
                }
                Step::Tighten { source, divisor } => {
                    self.tighten(&plan.steps[*source].0, divisor, row)
                }
            }
        }
        let body = self.farkas(self.named(last));
        self.close(body)
    }

    /// `body` under the `let`s of the rows it uses, each after those it
    /// uses.
    fn close(self, body: c::TmTree) -> Option<c::TmTree> {
        // A row can only mention earlier rows. Mark the transitive
        // dependencies before assigning indices, so discarded rows leave
        // no gaps. Never walk a growing nest of lets.
        let names: Vec<_> = (0..self.rows.len()).map(|i| self.name(i)).collect();
        let ids: BTreeMap<_, _> = names.iter().enumerate().map(|(i, x)| (x, i)).collect();
        let mut used = vec![false; names.len()];
        let mark = |t: &c::TmTree, used: &mut [bool]| {
            binding::visit(t, 0, &mut |u, _| {
                if let c::TmTree::Var { x } = u
                    && let Some(&i) = ids.get(x)
                {
                    used[i] = true;
                }
                false
            })
        };
        mark(&body, &mut used)?;
        for (i, (ty, value)) in self.rows.iter().enumerate().rev() {
            if used[i] {
                mark(ty, &mut used)?;
                mark(value, &mut used)?;
            }
        }
        let defs = names
            .into_iter()
            .zip(self.rows)
            .zip(used)
            .filter_map(|((x, (ty, value)), used)| used.then_some((x, ty, value)))
            .collect();
        binding::lets(body, defs)
    }
}

fn gcd(a: Z, b: Z) -> Z {
    if b.is_zero() {
        a
    } else {
        let r = &a % &b;
        gcd(b, r)
    }
}

/// `a / g` rounded down, for `g > 0`.
fn floor_div(a: &Z, g: &Z) -> Z {
    let q = a / g;
    if a.is_negative() && !(a % g).is_zero() {
        q - 1
    } else {
        q
    }
}

/// Find the first contradiction and record how the solver derived it.
fn refute(
    p: &mut Derivation,
    n: usize,
    rows: Vec<Row>,
    store: Option<&Plans>,
) -> Result<Row, GaveUp> {
    let Some(plans) = store else {
        let last = search(p, n, rows, None)?;
        return Ok(last);
    };
    use std::sync::atomic::Ordering::Relaxed;
    let key = plan::key(&rows);
    if let Some(bytes) = plans.store.read_plan(&key)
        && let Some(last) = plan::replay(p, &rows, &bytes)
    {
        plans.hits.fetch_add(1, Relaxed);
        return Ok(last);
    }
    plans.misses.fetch_add(1, Relaxed);
    let mut trace = plan::Trace::default();
    let last = search(p, n, rows, Some(&mut trace))?;
    if let Some(bytes) = trace.encode(&last) {
        plans.store.write_plan(key, bytes);
    }
    Ok(last)
}

fn search(
    p: &mut Derivation,
    n: usize,
    mut rows: Vec<Row>,
    mut trace: Option<&mut plan::Trace>,
) -> Result<Row, GaveUp> {
    let mut inexact = false;
    loop {
        // Dedupe: the strongest row per coefficient vector.
        let mut best: BTreeMap<Vec<Z>, Row> = BTreeMap::new();
        for row in rows {
            if plan::contradiction(&row) {
                return Ok(row);
            }
            if row.e.iter().all(Zero::is_zero) {
                continue;
            }
            match best.get(&row.e) {
                Some(b) if b.r <= row.r => {}
                _ => {
                    best.insert(row.e.clone(), row);
                }
            }
        }
        rows = best.into_values().collect();
        if p.steps.len() > ROWS {
            return Err(GaveUp::Cap("rows", ROWS));
        }
        // Omega's equality step: an equality (`e <= r` and `-e <= -r`)
        // with a unit coefficient eliminates its atom exactly.
        let equality = rows.iter().enumerate().find_map(|(i, x)| {
            let j = x.e.iter().position(|v| v.magnitude().is_one())?;
            let opposite = -&x.r;
            let k = rows
                .iter()
                .position(|y| y.r == opposite && y.e.iter().zip(&x.e).all(|(a, b)| *a == -b))?;
            Some((i, k, j))
        });
        if let Some((i, k, j)) = equality {
            let (x, y) = (&rows[i], &rows[k]);
            let mut next = vec![];
            for (m, row) in rows.iter().enumerate() {
                if m == i || m == k {
                    continue;
                }
                let f = &row.e[j];
                if f.is_zero() {
                    next.push(row.clone());
                    continue;
                }
                // the side of the equality whose coefficient cancels `f`
                let (eq, ke) = if x.e[j].is_positive() != f.is_positive() {
                    (x, &x.e[j])
                } else {
                    (y, &y.e[j])
                };
                let combined = p
                    .combine(row, &ke.abs(), eq, &f.abs())
                    .ok_or(GaveUp::Cap("coefficient bits", BITS as usize))?;
                if let Some(trace) = &mut trace {
                    trace.record(&combined, row, eq, j);
                }
                next.push(combined);
            }
            rows = next;
            continue;
        }
        // Fourier–Motzkin: the atom whose elimination is exact, else the
        // one with the fewest new rows.
        let mut choice: Option<(bool, usize, usize)> = None;
        // Score each column without collecting candidate rows. Only
        // the chosen column needs a partition, in the original order.
        for j in 0..n {
            let (mut ups, mut downs) = (0, 0);
            let (mut unit_up, mut unit_down) = (true, true);
            for row in &rows {
                let a = &row.e[j];
                if a.is_positive() {
                    ups += 1;
                    unit_up &= a.is_one();
                } else if a.is_negative() {
                    downs += 1;
                    unit_down &= a.magnitude().is_one();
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
            return Err(if inexact {
                GaveUp::Inexact
            } else {
                GaveUp::NotImplied
            });
        };
        inexact |= !exact;
        let (mut next, mut ups, mut downs) = (vec![], vec![], vec![]);
        for row in rows {
            match row.e[j].sign() {
                num_bigint::Sign::Plus => ups.push(row),
                num_bigint::Sign::Minus => downs.push(row),
                num_bigint::Sign::NoSign => next.push(row),
            }
        }
        for u in &ups {
            for d in &downs {
                if p.steps.len() > ROWS {
                    return Err(GaveUp::Cap("rows", ROWS));
                }
                let row = p
                    .combine(u, &-&d.e[j], d, &u.e[j])
                    .ok_or(GaveUp::Cap("coefficient bits", BITS as usize))?;
                if let Some(trace) = &mut trace {
                    trace.record(&row, u, d, j);
                }
                next.push(row);
            }
        }
        rows = next;
    }
}

/// The comparisons a fact states, over `Nat`: `s <= t` facts (with their
/// proofs) and `!(s = t)`.
fn comparisons(h: &c::TmTree, prop: &c::TmTree) -> Vec<Fact> {
    let mut out = vec![];
    match prop {
        c::TmTree::Pi { domain, body } if matches!(&**body, c::TmTree::Const { name, .. } if name == "False") =>
        {
            match spine(domain) {
                Some(("Nat.le", args)) if args.len() == 2 => {
                    let (s, t) = (args[0].clone(), args[1].clone());
                    out.push(Fact::Le(
                        succ(t.clone()),
                        s.clone(),
                        apps(konst("Lin.not_le"), [s, t, h.clone()]),
                    ));
                }
                Some(("Eq", args)) if args.len() == 3 && is_nat(args[0]) => {
                    out.push(Fact::Ne(args[1].clone(), args[2].clone(), h.clone()));
                }
                // `!(a <= b)`, `!(a < b)`, `!(a = b)` on `Int`, by its parts.
                Some((name @ ("Int.le" | "Int.lt"), args)) if args.len() == 2 => {
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let (l, r) = int_sides(&a, &b);
                    let (lemma, s, t) = match name {
                        "Int.le" => ("Lin.not_le_pn", succ(r), l),
                        _ => ("Lin.not_lt_pn", r, l),
                    };
                    out.push(Fact::Le(s, t, apps(konst(lemma), [a, b, h.clone()])));
                }
                Some(("Eq", args)) if args.len() == 3 && is_int(args[0]) => {
                    let (a, b) = (args[1].clone(), args[2].clone());
                    let (l, r) = int_sides(&a, &b);
                    out.push(Fact::Ne(l, r, apps(konst("Lin.ne_pn"), [a, b, h.clone()])));
                }
                _ => {}
            }
        }
        _ => match spine(prop) {
            Some(("Nat.le", args)) if args.len() == 2 => {
                out.push(Fact::Le(args[0].clone(), args[1].clone(), h.clone()));
            }
            Some(("Eq", args)) if args.len() == 3 && is_nat(args[0]) => {
                eq_facts(args[1].clone(), args[2].clone(), h.clone(), &mut out);
            }
            Some((name @ ("Int.le" | "Int.lt"), args)) if args.len() == 2 => {
                let (a, b) = (args[0].clone(), args[1].clone());
                let (l, r) = int_sides(&a, &b);
                let (lemma, l) = match name {
                    "Int.le" => ("Lin.le_pn", l),
                    _ => ("Lin.lt_pn", succ(l)),
                };
                out.push(Fact::Le(l, r, apps(konst(lemma), [a, b, h.clone()])));
            }
            Some(("Eq", args)) if args.len() == 3 && is_int(args[0]) => {
                let (a, b) = (args[1].clone(), args[2].clone());
                let (l, r) = int_sides(&a, &b);
                eq_facts(l, r, apps(konst("Lin.eq_pn"), [a, b, h.clone()]), &mut out);
            }
            _ => {}
        },
    }
    out
}

/// The atoms a term mentions, read without adding them.
fn atoms_of(t: &c::TmTree, out: &mut Vec<c::TmTree>) {
    let mut scratch = Atoms::default();
    if let Ok(e) = scratch.read(t) {
        fn go(e: &Expr, out: &mut Vec<c::TmTree>) {
            match e {
                Expr::Lit(..) => {}
                Expr::Atom(t, _) => {
                    if !out.contains(t) {
                        out.push(t.clone());
                    }
                }
                Expr::Succ(_, a) | Expr::Mul(_, _, _, a, _) => go(a, out),
                Expr::Add(_, _, a, b) => {
                    go(a, out);
                    go(b, out);
                }
            }
        }
        go(&e, out);
    }
}

fn fact_atoms(f: &Fact) -> Vec<c::TmTree> {
    let mut out = vec![];
    match f {
        Fact::Le(s, t, _) | Fact::Ne(s, t, _) => {
            atoms_of(s, &mut out);
            atoms_of(t, &mut out);
        }
    }
    out
}

/// The facts reached from `start`'s atoms over `candidates`, and each
/// reached atom's own facts, until no new atom is reached: an integer
/// snapshot's bound (`PSigma.snd`), `to_nat(a - b) + b = a` where `b <= a`,
/// and the equations of an `Int` term's parts ([`int_facts`]).
fn reach(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    start: Vec<Fact>,
    candidates: &[(Fact, Vec<c::TmTree>)],
) -> Result<Vec<Fact>, GaveUp> {
    let mut reached: Vec<c::TmTree> = vec![];
    let mut taken: Vec<Fact> = vec![];
    let note = |atoms: &[c::TmTree], reached: &mut Vec<c::TmTree>| {
        for a in atoms {
            if !reached.contains(a) {
                reached.push(a.clone());
            }
        }
    };
    for f in start {
        note(&fact_atoms(&f), &mut reached);
        taken.push(f);
    }
    // A goal with no atoms (`False`) reaches every comparison in scope.
    if reached.is_empty() {
        for (_, atoms) in candidates {
            note(atoms, &mut reached);
        }
    }
    let mut rest: Vec<_> = candidates.iter().collect();
    let mut done = 0;
    let mut ints: Vec<c::TmTree> = vec![];
    loop {
        loop {
            let mut changed = false;
            let mut left = vec![];
            for entry @ (f, atoms) in rest {
                if atoms.iter().any(|a| reached.contains(a)) {
                    if taken.len() >= FACTS {
                        return Err(GaveUp::Cap("facts", FACTS));
                    }
                    note(atoms, &mut reached);
                    taken.push(f.clone());
                    changed = true;
                } else {
                    left.push(entry);
                }
            }
            rest = left;
            if !changed {
                break;
            }
        }
        if done == reached.len() {
            break;
        }
        // Each newly reached atom's own facts.
        while done < reached.len() {
            let a = reached[done].clone();
            done += 1;
            let mut own = vec![];
            // A subtraction is split later over its operands: their atoms
            // are reached too, with their own facts.
            if let Some(("Nat.sub", args)) = spine(&a) {
                for x in args {
                    let mut inner = vec![];
                    atoms_of(x, &mut inner);
                    for t in inner {
                        if !reached.contains(&t) {
                            reached.push(t);
                        }
                    }
                }
            }
            nat_facts(k, st, l, &a, &mut own);
            quotient_facts(&a, &mut own);
            if let Some(("Lin.ipos" | "Lin.ineg", args)) = spine(&a)
                && let [x] = args.as_slice()
                && !ints.contains(x)
            {
                ints.push((*x).clone());
                int_facts(x, &mut own);
                if let Some(value) = defined_field(k, st, l, x) {
                    let ((px, nx), (pv, nv)) = (int_parts(x), int_parts(&value));
                    eq_facts(px.clone(), pv, refl_nat(px), &mut own);
                    eq_facts(nx.clone(), nv, refl_nat(nx), &mut own);
                }
            }
            for f in own {
                note(&fact_atoms(&f), &mut reached);
                taken.push(f);
            }
        }
    }
    Ok(taken)
}

/// A quotient or remainder by a positive numeral, `a / m` or `a % m` (a
/// shift by a constant count divides by a power of two): `a % m < m` and
/// `a = a / m * m + a % m`, by the prelude's `Nat.mod_lt` and
/// `Nat.div_mod_eq` (`logic.hole.linear.facts`).
fn quotient_facts(a: &c::TmTree, own: &mut Vec<Fact>) {
    let Some(("Nat.div" | "Nat.mod", args)) = spine(a) else {
        return;
    };
    let [x, m] = args.as_slice() else {
        return;
    };
    if !numeral(m).is_some_and(|m| m > Z::zero()) {
        return;
    }
    for (prop, proof) in super::logic::quotient_gives_positive(x, m) {
        own.extend(comparisons(&proof, &prop));
    }
}

/// `t` one projection step on: `fst (mk x y)` is `x` and `snd (mk x y)` is
/// `y`, and a recursor at a constructor of an inductive type of the program
/// is that constructor's case at its fields (iota, which the kernel's
/// conversion confirms).
/// `None` for a constructor with a field of the type itself, whose case
/// also takes the recursor there.
pub(super) fn projected(k: &c::kernel::Kernel<'_>, t: &c::TmTree) -> Option<c::TmTree> {
    let (head, args) = spine(t)?;
    let major = *args.last()?;
    let (inner, inner_args) = spine(major)?;
    if let Some(part) = ["PSigma.fst", "PSigma.snd"].iter().position(|p| *p == head) {
        return (inner == "PSigma.mk" && inner_args.len() == 4)
            .then(|| inner_args[2 + part].clone());
    }
    let name = head.strip_suffix(".rec")?;
    let ind = k.inductives().find(|i| i.name == name)?;
    let j = ind.ctors.iter().position(|c| c.name == inner)?;
    let params = ind.params as usize;
    if args.len() != params + 1 + ind.ctors.len() + 1
        || inner_args.len() < params
        || recursive(ind, j)
    {
        return None;
    }
    let mut case = args[params + 1 + j].clone();
    for field in &inner_args[params..] {
        let c::TmTree::Lam { body, .. } = case else {
            return None;
        };
        case = super::holes::instantiate(&body, field);
    }
    Some(case)
}

/// Whether a field of constructor `j` of `ind` mentions `ind` itself.
fn recursive(ind: &Inductive, j: usize) -> bool {
    let mut ty = &ind.ctors[j].r#type;
    while let Term::Pi { domain, body } = ty {
        let mut found = false;
        let _ = binding::visit(&c::tree::embed(domain), 0, &mut |u, _| {
            found |= matches!(u, c::TmTree::Const { name, .. } if *name == ind.name);
            found
        });
        if found {
            return true;
        }
        ty = body;
    }
    false
}

/// `t` read as the kernel reads it: a field of a snapshot as the kernel's
/// projection of it ([`c::kernel::Kernel::as_read`]), and every field of a
/// value written out as that field, inside out (`projected`). The kernel
/// computes `t` to it, so a fact or goal read this way has the same proof
/// (`core.model`), and atoms that differ only so are one atom.
fn normal(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> c::TmTree {
    let t = match t {
        // A redex reads as what it reduces to, so that one value is one
        // atom however a contract instantiated it: `(fun x => model x) v`
        // is the model of `v`.
        c::TmTree::App { f, a } => {
            let f = normal(k, st, l, f);
            let a = normal(k, st, l, a);
            if let c::TmTree::Lam { body, .. } = &f {
                return normal(k, st, l, &super::holes::instantiate(body, &a));
            }
            c::tree::app(f, a)
        }
        // A field, a snapshot type and a function (a model function, as a
        // contract writes it) read as the kernel reads them
        // (`core.model`): the kernel computes each to that form, so atoms
        // that differ only so are one atom. So does a model that is a
        // number, as a generic contract writes it: a goal states the number
        // itself. Any other model stays as written: the facts in scope state
        // models so, and the kernel's form of one unfolds the fields under
        // it.
        c::TmTree::Field { .. } | c::TmTree::ShapeTy { .. } | c::TmTree::Lam { .. } => {
            return read(k, st, l, t);
        }
        c::TmTree::Model { r, .. } if **r == konst("Nat") => return read(k, st, l, t),
        _ => return t.clone(),
    };
    // ops.by.prop allows pow2 at a numeral, including the public std
    // wrapper. Its name only selects a candidate. Require conversion in
    // this context, without opening arbitrary client definitions.
    if let c::TmTree::App { f, a } = &t
        && matches!(&**f, c::TmTree::Const { name, levels } if name == "std::logical::pow2" && levels.is_empty())
        && let Some(e) = numeral(a).and_then(|e| u32::try_from(e).ok())
        && u64::from(e) <= BITS
    {
        let value = num(num_traits::Pow::pow(Z::from(2), e));
        if super::search::same(k, st, l, &t, &value) {
            return value;
        }
    }
    match projected(k, &t).or_else(|| model_field(k, st, l, &t)) {
        Some(u) => normal(k, st, l, &u),
        None => t,
    }
}

/// A field of a value's model, `model(x).f` as a contract writes it, as the
/// kernel reads it: that field of `x` itself, which a goal can state
/// directly. `None` where the model of `x` is not written out there, as for
/// an enum.
fn model_field(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let c::TmTree::App { f, a } = t else {
        return None;
    };
    if !matches!(&**a, c::TmTree::Model { .. }) || !spine(f)?.0.ends_with(".rec") {
        return None;
    }
    let model = read(k, st, l, a);
    projected(k, &c::tree::app((**f).clone(), model))
}

/// [`normal`] of `t` as the kernel reads it, or `t` when the kernel
/// reads it as it is.
fn read(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> c::TmTree {
    let id = c::tree::id(st, t);
    match k.as_read(st, l, &id) {
        Some(r) if r != id => {
            let r = c::tree::tree(st, r);
            normal(k, st, l, &r)
        }
        _ => t.clone(),
    }
}

impl Fact {
    fn normal(
        self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
    ) -> Fact {
        match self {
            Fact::Le(a, b, h) => Fact::Le(normal(k, st, l, &a), normal(k, st, l, &b), h),
            Fact::Ne(a, b, h) => Fact::Ne(normal(k, st, l, &a), normal(k, st, l, &b), h),
        }
    }
}

/// A field of a defined variable's model (`core.ctx`), `rec .. x` with
/// `x := v`: the field of `v`, as the kernel reduces it (`Eq.refl`) and
/// written as the facts write it ([`normal`]). A range's end is a field of
/// the range a loop starts from.
fn defined_field(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let (head, args) = spine(t)?;
    let c::TmTree::Var { x } = args.last()? else {
        return None;
    };
    if !head.ends_with(".rec")
        || !matches!(
            c::kernel::lookup(l, x.as_str()),
            Some(c::LogicalTy::Defined { .. })
        )
    {
        return None;
    }
    let value = super::search::reduce_head(k, st, l, t)?;
    Some(normal(k, st, l, &value))
}

/// A `Nat` atom's own facts: an integer snapshot's bound,
/// `to_nat(a - b) + b = a` where `b <= a`, and the model of a defined
/// variable (`core.ctx`) equal to that of its value, one definition at a
/// time (`Eq.refl`: the kernel unfolds the definition).
fn nat_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::TmTree,
    taken: &mut Vec<Fact>,
) {
    if let Some(("PSigma.fst", args)) = spine(a)
        && let [_, _, c::TmTree::Var { x }] = args.as_slice()
        && let Some(c::LogicalTy::Defined { value, .. }) = c::kernel::lookup(l, x.as_str())
        && let Some(value) = snapshot_number(&c::tree::tree(st, *value))
            .or_else(|| super::search::reduce_head(k, st, l, a))
    {
        eq_facts(a.clone(), value, refl_nat(a.clone()), taken);
    }
    if let Some(value) = defined_field(k, st, l, a) {
        eq_facts(a.clone(), value, refl_nat(a.clone()), taken);
    }
    if let Some(("PSigma.fst", args)) = spine(a)
        && let [ty, fam, r] = args.as_slice()
        && let Some(bound) = unsigned_range_bound(fam)
        && let c::TmTree::App { f, .. } = a
        && let Some(levels) = head_levels(f)
    {
        let snd = apps(
            c::tree::c("PSigma.snd", &levels),
            [(*ty).clone(), (*fam).clone(), (*r).clone()],
        );
        taken.push(Fact::Le(a.clone(), bound, snd));
    }
    // A snapshot made of a value, `PSigma.fst (PSigma.mk x p)`, is `x`
    // (a projection of a constructor: `Eq.refl`).
    if numeral(a).is_none()
        && let Some(("PSigma.fst", args)) = spine(a)
        && let [_, _, pair] = args.as_slice()
        && let Some(x) = snapshot_number(pair)
    {
        eq_facts(a.clone(), x, refl_nat(a.clone()), taken);
    }
    sequence_length_facts(a, taken);
    if let Some(("Int.toNat", args)) = spine(a)
        && let [d, h0] = args.as_slice()
        && let Some(("Int.subNatNat", ab)) = spine(d)
        && let [m, s] = ab.as_slice()
        && let Some(h) = super::search::order_le(k, st, l, s, m)
    {
        let sum = add(a.clone(), (*s).clone());
        let eq = apps(
            konst("Int.toNat_subNatNat_add"),
            [(*m).clone(), (*s).clone(), (*h0).clone(), h],
        );
        eq_facts(sum, (*m).clone(), eq, taken);
    }
}

/// The number of a snapshot written as a pair, `PSigma.mk _ _ n p`, as
/// written: a defined variable's value (`core.ctx`) keeps its operation
/// (`Nat.sub x 1`) rather than the kernel's normal form of it.
fn snapshot_number(t: &c::TmTree) -> Option<c::TmTree> {
    match spine(t) {
        Some(("PSigma.mk", args)) if args.len() == 4 => Some(args[2].clone()),
        _ => None,
    }
}

/// A sequence snapshot's length, `len E (PSigma.fst (List E) R s)`: what
/// `R` proves of it by `PSigma.snd`. A slice's `R` is
/// `fun l => uW.fits (len E l)`, a range; an array's is
/// `fun l => len E l = n`, its length.
fn sequence_length_facts(a: &c::TmTree, out: &mut Vec<Fact>) {
    let Some(("List.length", args)) = spine(a) else {
        return;
    };
    let [_, s] = args.as_slice() else { return };
    let Some(("PSigma.fst", fst)) = spine(s) else {
        return;
    };
    let [ty, fam, r] = fst.as_slice() else { return };
    let (c::TmTree::Lam { body, .. }, c::TmTree::App { f, .. }) = (fam, s) else {
        return;
    };
    let Some(levels) = head_levels(f) else { return };
    let of_bound = |t: &c::TmTree| {
        matches!(spine(t), Some(("List.length", xs))
            if matches!(xs.as_slice(), [_, c::TmTree::Bound { i: 0 }]))
    };
    let snd = || {
        apps(
            c::tree::c("PSigma.snd", &levels),
            [(*ty).clone(), (*fam).clone(), (*r).clone()],
        )
    };
    match body.as_ref() {
        c::TmTree::App { f: fits, a: len } if of_bound(len) => {
            if let Some(bound) = unsigned_range_bound(fits) {
                out.push(Fact::Le(a.clone(), bound, snd()));
            }
        }
        _ => {
            if let Some(("Eq", eq)) = spine(body)
                && let [_, len, n] = eq.as_slice()
                && of_bound(len)
                && super::holes::unshift(n, u32::MAX).is_some()
            {
                eq_facts(a.clone(), (*n).clone(), snd(), out);
            }
        }
    }
}

/// The facts of an `Int` term `x`'s parts (`Lin.*_pn`): a sum's,
/// difference's, negation's and multiple's by a numeral are equations of
/// its operands' parts; `m - n` of naturals', of `m` and `n`; a signed
/// snapshot's are its bound (`Lin.mag_pos`, `Lin.mag_neg`).
fn int_facts(x: &c::TmTree, out: &mut Vec<Fact>) {
    let (px, nx) = int_parts(x);
    let lit = |t: &c::TmTree| match spine(int_value(t)) {
        Some(("Int.ofNat", a)) if a.len() == 1 && numeral(a[0]).is_some() => Some(a[0].clone()),
        _ => None,
    };
    // A constructor's parts are naturals by computing (`Eq.refl`).
    for part in [&px, &nx] {
        if numeral(part).is_none()
            && let Some(v) = int_part_value(part)
        {
            eq_facts(part.clone(), v.clone(), refl_nat(v), out);
        }
    }
    match spine(x) {
        Some((op @ ("Int.add" | "Int.sub"), args)) if args.len() == 2 => {
            let (a, b) = (args[0].clone(), args[1].clone());
            let ((pa, na), (pb, nb)) = (int_parts(&a), int_parts(&b));
            let (lemma, left, right) = match op {
                "Int.add" => ("Lin.add_pn", add(na, nb), add(pa, pb)),
                _ => ("Lin.sub_pn", add(na, pb), add(pa, nb)),
            };
            eq_facts(
                add(px, left),
                add(right, nx),
                apps(konst(lemma), [a, b]),
                out,
            );
        }
        Some(("Int.neg", args)) if args.len() == 1 => {
            let a = args[0].clone();
            let (pa, na) = int_parts(&a);
            eq_facts(px, na, apps(konst("Lin.negate_pos"), [a.clone()]), out);
            eq_facts(nx, pa, apps(konst("Lin.negate_neg"), [a]), out);
        }
        Some(("Int.mul", args)) if args.len() == 2 => {
            let (a, b) = (args[0].clone(), args[1].clone());
            let (k, t, right) = match (lit(&a), lit(&b)) {
                (Some(k), _) => (k, b, false),
                (None, Some(k)) => (k, a, true),
                (None, None) => return,
            };
            let (pt, nt) = int_parts(&t);
            let mul = |u: c::TmTree| apps(konst("Nat.mul"), [k.clone(), u]);
            let (lp, ln) = if right {
                ("Lin.mul_pos_r", "Lin.mul_neg_r")
            } else {
                ("Lin.mul_pos", "Lin.mul_neg")
            };
            eq_facts(px, mul(pt), apps(konst(lp), [k.clone(), t.clone()]), out);
            eq_facts(nx, mul(nt), apps(konst(ln), [k.clone(), t]), out);
        }
        Some(("Int.subNatNat", args)) if args.len() == 2 => {
            let (m, n) = (args[0].clone(), args[1].clone());
            eq_facts(
                add(px, n.clone()),
                add(m.clone(), nx),
                apps(konst("Lin.subNatNat_pn"), [m, n]),
                out,
            );
        }
        Some(("PSigma.fst", args))
            if args.len() == 3
                && is_int(args[0])
                && let Some(bound) = signed_range_bound(args[1])
                && let c::TmTree::App { f, .. } = x
                && let Some(levels) = head_levels(f) =>
        {
            let snd = apps(
                c::tree::c("PSigma.snd", &levels),
                [args[0].clone(), args[1].clone(), args[2].clone()],
            );
            out.push(Fact::Le(
                px,
                bound.clone(),
                apps(
                    konst("Lin.mag_pos"),
                    [x.clone(), bound.clone(), snd.clone()],
                ),
            ));
            out.push(Fact::Le(
                nx,
                succ(bound.clone()),
                apps(konst("Lin.mag_neg"), [x.clone(), bound, snd]),
            ));
        }
        _ => {}
    }
}

/// `fun n => n`.
fn is_identity(t: &c::TmTree) -> bool {
    matches!(t, c::TmTree::Lam { body, .. } if **body == c::TmTree::Bound { i: 0 })
}

/// The bound `max` of an unsigned snapshot's range: the prelude's
/// `uW.fits` (`c::kernel::fits_name`), `max = 2^W - 1`, or the range
/// written out, `fun v => v <= max`.
fn unsigned_range_bound(fam: &c::TmTree) -> Option<c::TmTree> {
    match fam {
        c::TmTree::Const { name, .. } => [8u32, 16, 32, 64, 128]
            .into_iter()
            .find(|w| *name == c::kernel::fits_name(*w, false))
            .map(|w| c::TmTree::Nat {
                n: (u128::MAX >> (128 - w)).to_string(),
            }),
        c::TmTree::Lam { body, .. } => match spine(body) {
            Some(("Nat.le", le_args)) => match le_args.as_slice() {
                [c::TmTree::Bound { i: 0 }, bound @ c::TmTree::Nat { .. }] => {
                    Some((*bound).clone())
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// The bound `max` of a signed snapshot's range, on the magnitude: the
/// prelude's `iW.fits`, `max = 2^(W-1) - 1`, or the range written out,
/// `fun v => Int.rec (fun n => n) (fun n => n) v <= max`.
fn signed_range_bound(fam: &c::TmTree) -> Option<c::TmTree> {
    match fam {
        c::TmTree::Const { name, .. } => [8u32, 16, 32, 64, 128]
            .into_iter()
            .find(|w| *name == c::kernel::fits_name(*w, true))
            .map(|w| c::TmTree::Nat {
                n: (u128::MAX >> (129 - w)).to_string(),
            }),
        c::TmTree::Lam { body, .. } => {
            let (_, le_args) = spine(body).filter(|(h, _)| *h == "Nat.le")?;
            let [mag, bound @ c::TmTree::Nat { .. }] = le_args.as_slice() else {
                return None;
            };
            let (_, rec_args) = spine(mag).filter(|(h, _)| *h == "Int.rec")?;
            match rec_args.as_slice() {
                [_, on, neg, c::TmTree::Bound { i: 0 }] if is_identity(on) && is_identity(neg) => {
                    Some((*bound).clone())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn head_levels(t: &c::TmTree) -> Option<Vec<u32>> {
    let mut f = t;
    while let c::TmTree::App { f: g, .. } = f {
        f = g;
    }
    match f {
        c::TmTree::Const { levels, .. } => Some(levels.clone()),
        _ => None,
    }
}

/// `Nat.sub a b` subterms of the facts' terms.
fn subtractions(t: &c::TmTree, out: &mut Vec<(c::TmTree, c::TmTree)>) {
    if let Some(("Nat.sub", args)) = spine(t)
        && let [a, b] = args.as_slice()
    {
        let p = ((*a).clone(), (*b).clone());
        if !out.contains(&p) {
            out.push(p);
        }
    }
    if let c::TmTree::App { f, a } = t {
        subtractions(f, out);
        subtractions(a, out);
    }
}

/// `False` from the facts, splitting on `!=` facts and `Nat` subtractions
/// (at most `SPLITS` deep).
fn cases(
    facts: Vec<Fact>,
    splits: usize,
    fresh: &mut usize,
    store: Option<&Plans>,
    compact: bool,
) -> Result<c::TmTree, GaveUp> {
    // A `!=` fact splits first; then a subtraction not yet split.
    if let Some(i) = facts.iter().position(|f| matches!(f, Fact::Ne(..))) {
        let Fact::Ne(s, t, h) = facts[i].clone() else {
            unreachable!()
        };
        if splits >= SPLITS {
            return Err(GaveUp::Cap("splits", SPLITS));
        }
        // Another `!=` of the same two terms says no more.
        let mut rest = facts;
        rest.retain(
            |f| !matches!(f, Fact::Ne(a, b, _) if (*a == s && *b == t) || (*a == t && *b == s)),
        );
        let branch = |cmp: (c::TmTree, c::TmTree),
                      rest: &[Fact],
                      fresh: &mut usize|
         -> Result<c::TmTree, GaveUp> {
            *fresh += 1;
            let x = format!("$lin.h{fresh}");
            let mut fs = rest.to_vec();
            fs.push(Fact::Le(cmp.0.clone(), cmp.1.clone(), var(&x)));
            let body = cases(fs, splits + 1, fresh, store, compact)?;
            Ok(c::TmTree::Lam {
                domain: Box::new(le(cmp.0, cmp.1)),
                body: Box::new(binding::var(body, &x).ok_or(GaveUp::NotImplied)?),
            })
        };
        let k1 = branch((succ(s.clone()), t.clone()), &rest, fresh)?;
        let k2 = branch((succ(t.clone()), s.clone()), &rest, fresh)?;
        return Ok(apps(konst("Lin.split_ne"), [s, t, h, k1, k2]));
    }
    let mut subs = vec![];
    for f in &facts {
        if let Fact::Le(s, t, _) = f {
            subtractions(s, &mut subs);
            subtractions(t, &mut subs);
        }
    }
    // A subtraction whose cases are already facts is not split again.
    let open = subs.into_iter().find(|(a, b)| {
        let sum = apps(
            konst("Nat.add"),
            [apps(konst("Nat.sub"), [a.clone(), b.clone()]), b.clone()],
        );
        !facts
            .iter()
            .any(|f| matches!(f, Fact::Le(s, t, _) if *s == sum && t == a))
            && !facts.iter().any(|f| {
                matches!(f, Fact::Le(s, t, _)
                    if *s == apps(konst("Nat.sub"), [a.clone(), b.clone()]) && *t == num(0))
            })
    });
    match open {
        Some((a, b)) if splits < SPLITS => {
            let diff = apps(konst("Nat.sub"), [a.clone(), b.clone()]);
            *fresh += 1;
            let (h1, e1) = (format!("$lin.h{fresh}"), format!("$lin.e{fresh}"));
            let sum = apps(konst("Nat.add"), [diff.clone(), b.clone()]);
            let mut fs = facts.clone();
            fs.push(Fact::Le(b.clone(), a.clone(), var(&h1)));
            fs.push(Fact::Le(
                sum.clone(),
                a.clone(),
                apps(konst("Nat.le_of_eq'"), [sum.clone(), a.clone(), var(&e1)]),
            ));
            fs.push(Fact::Le(
                a.clone(),
                sum.clone(),
                apps(konst("Nat.ge_of_eq'"), [sum.clone(), a.clone(), var(&e1)]),
            ));
            let body = cases(fs, splits + 1, fresh, store, compact)?;
            let k1 = lam2(
                le(b.clone(), a.clone()),
                &h1,
                c::tree::eq(nat_ty(), sum, a.clone()),
                &e1,
                body,
            )
            .ok_or(GaveUp::NotImplied)?;
            *fresh += 1;
            let (h2, e2) = (format!("$lin.h{fresh}"), format!("$lin.e{fresh}"));
            let mut fs = facts;
            fs.push(Fact::Le(succ(a.clone()), b.clone(), var(&h2)));
            fs.push(Fact::Le(
                diff.clone(),
                num(0),
                apps(konst("Nat.le_of_eq'"), [diff.clone(), num(0), var(&e2)]),
            ));
            let body = cases(fs, splits + 1, fresh, store, compact)?;
            let k2 = lam2(
                le(succ(a.clone()), b.clone()),
                &h2,
                c::tree::eq(nat_ty(), diff, num(0)),
                &e2,
                body,
            )
            .ok_or(GaveUp::NotImplied)?;
            Ok(apps(konst("Lin.split_sub"), [a, b, k1, k2]))
        }
        Some(_) => Err(GaveUp::Cap("splits", SPLITS)),
        None => one_case(facts, fresh, store, compact),
    }
}

/// `fun (x : A) (y : B) => body`.
fn lam2(a: c::TmTree, x: &str, b: c::TmTree, y: &str, body: c::TmTree) -> Option<c::TmTree> {
    let inner = c::TmTree::Lam {
        domain: Box::new(b),
        body: Box::new(binding::var(body, y)?),
    };
    Some(c::TmTree::Lam {
        domain: Box::new(a.clone()),
        body: Box::new(binding::var(inner, x)?),
    })
}

/// A successful numeric search. Choose a proof encoding only after
/// enforcing the same limits, and keep the plan on a path miss.
struct Case {
    atoms: Atoms,
    inputs: Vec<Input>,
    plan: Derivation,
    last: Row,
}

impl Case {
    fn prepare(facts: Vec<Fact>, store: Option<&Plans>) -> Result<Self, GaveUp> {
        let mut atoms = Atoms::default();
        let mut inputs = vec![];
        for fact in facts {
            if let Fact::Le(lhs, rhs, proof) = fact {
                inputs.push(Input {
                    left_expr: atoms.read(&lhs)?,
                    right_expr: atoms.read(&rhs)?,
                    lhs,
                    rhs,
                    proof,
                });
            }
        }
        let n = atoms.terms.len();
        for (i, a) in atoms.terms.iter().enumerate() {
            inputs.push(Input {
                left_expr: Expr::Lit(num(0), Z::zero()),
                right_expr: Expr::Atom(a.clone(), i),
                lhs: num(0),
                rhs: a.clone(),
                proof: apps(konst("Nat.zero_le'"), [a.clone()]),
            });
        }
        let mut plan = Derivation::default();
        let mut rows = Vec::with_capacity(inputs.len());
        for input in &inputs {
            rows.push(
                plan.input(&input.left_expr, &input.right_expr, n)
                    .ok_or(GaveUp::Cap("coefficients", 127))?,
            );
        }
        let rows = rows.into_iter().map(|r| plan.tighten(r)).collect();
        let last = refute(&mut plan, n, rows, store).map_err(|e| match e {
            GaveUp::NotImplied | GaveUp::Inexact if !atoms.nonlinear.is_empty() => {
                GaveUp::NonLinear(atoms.nonlinear.clone())
            }
            e => e,
        })?;
        Ok(Self {
            atoms,
            inputs,
            plan,
            last,
        })
    }

    fn tree(self, fresh: &mut usize, compact: bool) -> Result<c::TmTree, GaveUp> {
        let Self {
            atoms,
            inputs,
            plan,
            last,
        } = self;
        let n = atoms.terms.len();
        let entries: Vec<(usize, c::TmTree)> = atoms.terms.iter().cloned().enumerate().collect();
        *fresh += 1;
        let env_name = format!("$lin.env{fresh}");
        let prefix = format!("$lin.{fresh}.");
        let p = Proof {
            env: var(&env_name),
            n,
            rows: vec![],
            prefix: &prefix,
        };
        let body = if compact && let Some(terms) = plan.weights(&last) {
            p.farkas(p.balanced(&inputs, &terms))
        } else {
            p.canonical_proof(&inputs, &plan, &last)
                .ok_or(GaveUp::NotImplied)?
        };
        let env = table(&entries, num(0));
        let body = c::TmTree::LetE {
            ty: Box::new(c::TmTree::Pi {
                domain: Box::new(nat_ty()),
                body: Box::new(nat_ty()),
            }),
            value: Box::new(env),
            body: Box::new(binding::var(body, &env_name).ok_or(GaveUp::NotImplied)?),
        };
        share(body, &atoms).ok_or(GaveUp::NotImplied)
    }
}

fn one_case(
    facts: Vec<Fact>,
    fresh: &mut usize,
    store: Option<&Plans>,
    compact: bool,
) -> Result<c::TmTree, GaveUp> {
    Case::prepare(facts, store)?.tree(fresh, compact)
}

/// `body` with each atom, each numeral written as a term, and each `Int`
/// they split, written once: a `let` of it over `body`, which names it
/// everywhere else. Every row and lemma restates its terms, so without
/// this a certificate repeats each of them once per mention.
fn share(body: c::TmTree, atoms: &Atoms) -> Option<c::TmTree> {
    share_terms(body, share_candidates(atoms))
}

fn share_candidates(atoms: &Atoms) -> Vec<(c::TmTree, c::TmTree)> {
    let mut shared: Vec<(c::TmTree, c::TmTree)> = vec![];
    for t in atoms.terms.iter().chain(&atoms.numerals) {
        if let Some(("Lin.ipos" | "Lin.ineg", args)) = spine(t)
            && let [x] = args[..]
            && !trivial(x)
            && !shared.iter().any(|(s, _)| s == x)
        {
            shared.push((x.clone(), konst("Int")));
        }
        if !trivial(t) && !shared.iter().any(|(s, _)| s == t) {
            shared.push((t.clone(), nat_ty()));
        }
    }
    shared
}

/// Keep the established order, including swap_remove's tie break. A
/// containing expression is bound closer to the body so its definition
/// can refer to the parts it shares with other expressions.
fn share_terms(body: c::TmTree, shared: Vec<(c::TmTree, c::TmTree)>) -> Option<c::TmTree> {
    if shared.is_empty() {
        return Some(body);
    }
    // An occurrence inside a larger match will move into its let value.
    // Include those occurrences when deciding which terms to keep.
    let mut used = vec![false; shared.len()];
    binding::visit(&body, 0, &mut |t, _| {
        if !trivial(t)
            && let Some(i) = shared.iter().position(|(s, _)| s == t)
        {
            used[i] = true;
        }
        false
    })?;
    let ordered = share_order(shared, used);
    let close = |term, scope: &[(c::TmTree, c::TmTree)]| {
        binding::bind(term, &|t| {
            if trivial(t) {
                return None;
            }
            scope.iter().position(|(s, _)| s == t).map(|i| i as u32)
        })
    };
    let mut out = close(body, &ordered)?;
    for (i, (term, ty)) in ordered.iter().enumerate() {
        out = c::TmTree::LetE {
            ty: Box::new(ty.clone()),
            value: Box::new(close(term.clone(), &ordered[i + 1..])?),
            body: Box::new(out),
        };
    }
    Some(out)
}

fn share_order(
    mut shared: Vec<(c::TmTree, c::TmTree)>,
    mut used: Vec<bool>,
) -> Vec<(c::TmTree, c::TmTree)> {
    let mut ordered = Vec::with_capacity(shared.len());
    while !shared.is_empty() {
        let i = (0..shared.len())
            .find(|&i| {
                !(0..shared.len())
                    .any(|j| j != i && super::search::occurs(&shared[i].0, &shared[j].0))
            })
            .unwrap_or(0);
        let def = shared.swap_remove(i);
        if used.swap_remove(i) {
            ordered.push(def);
        }
    }
    ordered
}

/// A term no larger than its name would be.
fn trivial(t: &c::TmTree) -> bool {
    matches!(
        t,
        c::TmTree::Var { .. }
            | c::TmTree::Bound { .. }
            | c::TmTree::Nat { .. }
            | c::TmTree::Const { .. }
    )
}

/// The value of each power of two `pow2(e)` (the prelude's, which Core
/// states shifts with) at a numeral `e` that the facts mention, as two
/// facts: `pow2(8) = 256` is `pow2(8) <= 256` and `256 <= pow2(8)`, each by
/// `Nat.le.refl 256`, which the kernel converts by computing the power
/// (`logic.hole.linear.facts`). The power stays an atom; no other call is
/// computed.
fn powers(facts: &[Fact]) -> Vec<Fact> {
    let mut found: Vec<(c::TmTree, Z)> = vec![];
    let mut visit = |t: &c::TmTree| {
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if let Some((name, args)) = spine(t)
                && name == "pow2"
                && let [e] = args[..]
                && !found.iter().any(|(u, _)| u == t)
                && let Some(e) = numeral(e).and_then(|e| u32::try_from(e).ok())
                && u64::from(e) <= BITS
            {
                found.push((t.clone(), num_traits::Pow::pow(Z::from(2), e)));
            }
            if let c::TmTree::App { f, a } = t {
                stack.push(f);
                stack.push(a);
            }
        }
    };
    for f in facts {
        let (Fact::Le(s, t, _) | Fact::Ne(s, t, _)) = f;
        visit(s);
        visit(t);
    }
    found
        .into_iter()
        .flat_map(|(t, v)| {
            let refl = apps(konst("Nat.le.refl"), [num(&v)]);
            [
                Fact::Le(t.clone(), num(&v), refl.clone()),
                Fact::Le(num(&v), t, refl),
            ]
        })
        .collect()
}

/// A proof of `goal` by `linear`, or why not. Goals: `a <= b` (so also
/// `a < b`), `a = b` and `!(a = b)` on `Nat`, the same and `a < b` on
/// `Int`, and `False`.
pub(super) fn prove(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Result<c::TmTree, GaveUp> {
    prove_with(k, st, l, goal, None)
}

pub(super) fn prove_with(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    store: Option<&Plans>,
) -> Result<c::TmTree, GaveUp> {
    let (id, tree) = checked(k, st, l, goal, store, Output::Tree)?;
    Ok(tree.unwrap_or_else(|| c::tree::tree(st, id)))
}

/// An explicit hole can keep the ID already checked by the kernel.
pub(super) fn prove_id(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    store: Option<&Plans>,
) -> Result<c::Tm, GaveUp> {
    checked(k, st, l, goal, store, Output::Stored).map(|(id, _)| id)
}

#[derive(Clone, Copy, PartialEq)]
enum Output {
    Tree,
    Stored,
}

#[derive(Clone, Copy, PartialEq)]
enum Encoding {
    Direct(Output),
    Compact,
    Canonical,
}

enum Candidate {
    Tree(c::TmTree),
    Stored(c::Tm),
}

fn checked(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    store: Option<&Plans>,
    output: Output,
) -> Result<(c::Tm, Option<c::TmTree>), GaveUp> {
    let r = proverb_core::prof::time(11, 12, || checked_(k, st, l, goal, store, output));
    if r.is_ok() { proverb_core::prof::add(13, 1); }
    r
}
fn checked_(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    store: Option<&Plans>,
    output: Output,
) -> Result<(c::Tm, Option<c::TmTree>), GaveUp> {
    let goal = normal(k, st, l, goal);
    let a = super::search::prop(st, &goal);
    // A kernel rejection can fall back to the previous encoding. A
    // numeric search failure, including any cap, always returns at once.
    for encoding in [
        Encoding::Direct(output),
        Encoding::Compact,
        Encoding::Canonical,
    ] {
        let (id, tree) = match build(
            k,
            st,
            l,
            &goal,
            if encoding == Encoding::Canonical {
                None
            } else {
                store
            },
            encoding,
        )? {
            Candidate::Tree(t) => (c::tree::id(st, &t), Some(t)),
            Candidate::Stored(id) => (id, None),
        };
        if k.has_type(st, l, &id, &a) {
            return Ok((id, tree));
        }
    }
    Err(GaveUp::NotImplied)
}

fn build(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    store: Option<&Plans>,
    encoding: Encoding,
) -> Result<Candidate, GaveUp> {
    let compact = encoding != Encoding::Canonical;
    // Reachability may visit a premise in many rounds, and equality
    // goals run it in both directions. Read each premise's atoms once.
    let candidates: Vec<_> = super::search::facts_in_scope(k, st, l)
        .into_iter()
        .flat_map(|(h, p)| comparisons(&h, &p))
        .map(|f| {
            let f = f.normal(k, st, l);
            let atoms = fact_atoms(&f);
            (f, atoms)
        })
        .collect();
    let mut fresh = 0;
    let facts_for = |st: &mut Store, start: Vec<Fact>| -> Result<Vec<Fact>, GaveUp> {
        let mut facts: Vec<Fact> = reach(k, st, l, start, &candidates)?
            .into_iter()
            .map(|f| f.normal(k, st, l))
            .collect();
        let powers = powers(&facts);
        facts.extend(powers);
        Ok(facts)
    };
    let refute_with = |st: &mut Store, start, fresh: &mut usize| {
        cases(facts_for(st, start)?, 0, fresh, store, compact)
    };
    let close = |x: &c::TmTree, y: &c::TmTree, h: &str, body| -> Result<_, GaveUp> {
        let lam = c::TmTree::Lam {
            domain: Box::new(le(succ(y.clone()), x.clone())),
            body: Box::new(binding::var(body, h).ok_or(GaveUp::NotImplied)?),
        };
        Ok(apps(konst("Nat.le_of_not_lt"), [x.clone(), y.clone(), lam]))
    };
    let le_goal = |st: &mut Store,
                   x: &c::TmTree,
                   y: &c::TmTree,
                   fresh: &mut usize|
     -> Result<c::TmTree, GaveUp> {
        // `x <= y` by `Nat.le_of_not_lt`, refuting `y < x`.
        *fresh += 1;
        let h = format!("$lin.goal{fresh}");
        let body = refute_with(
            st,
            vec![Fact::Le(succ(y.clone()), x.clone(), var(&h))],
            fresh,
        )?;
        close(x, y, &h, body)
    };
    let proof = match goal {
        c::TmTree::Const { name, .. } if name == "False" => refute_with(st, vec![], &mut fresh)?,
        // `@false`, `false === true`: as `False`.
        _ if *goal == c::tree::eq(c::tree::bool_ty(), konst("Bool.false"), konst("Bool.true")) => {
            apps(
                c::tree::c("False.elim", &[0]),
                [goal.clone(), refute_with(st, vec![], &mut fresh)?],
            )
        }
        c::TmTree::Pi { domain, body } if **body == false_ty() => {
            let Some(("Eq", args)) = spine(domain) else {
                return Err(GaveUp::NotImplied);
            };
            let [ty, _, _] = args.as_slice() else {
                return Err(GaveUp::NotImplied);
            };
            if !is_nat(ty) && !is_int(ty) {
                return Err(GaveUp::NotImplied);
            }
            fresh += 1;
            let h = format!("$lin.goal{fresh}");
            let start = comparisons(&var(&h), domain);
            let body = refute_with(st, start, &mut fresh)?;
            c::TmTree::Lam {
                domain: domain.clone(),
                body: Box::new(binding::var(body, &h).ok_or(GaveUp::NotImplied)?),
            }
        }
        _ => match spine(goal) {
            Some(("Nat.le", args)) if args.len() == 2 => {
                let (x, y) = (args[0], args[1]);
                fresh += 1;
                let h = format!("$lin.goal{fresh}");
                let facts = facts_for(st, vec![Fact::Le(succ(y.clone()), x.clone(), var(&h))])?;
                let body = if let Encoding::Direct(output) = encoding
                    && direct::unsplit(&facts)
                {
                    // First comes the negated goal. The zero bounds are
                    // appended in prepare. Neither may be a path premise.
                    let end = facts.len();
                    let case = Case::prepare(facts, store)?;
                    if let Some(path) = direct::path(&case.inputs[1..end], x, y) {
                        return Ok(Candidate::Tree(path));
                    }
                    if output == Output::Stored
                        && let Some(id) = direct::stored(st, &case, x, y, &h)
                    {
                        return Ok(Candidate::Stored(id));
                    }
                    case.tree(&mut fresh, compact)?
                } else {
                    cases(facts, 0, &mut fresh, store, compact)?
                };
                close(x, y, &h, body)?
            }
            Some(("Eq", args)) if args.len() == 3 && is_nat(args[0]) => {
                let (x, y) = (args[1], args[2]);
                let p = le_goal(st, x, y, &mut fresh)?;
                let q = le_goal(st, y, x, &mut fresh)?;
                apps(konst("Nat.le_antisymm'"), [x.clone(), y.clone(), p, q])
            }
            // On `Int`, the same goal over the parts (`Lin.pn_le` and the
            // rest).
            Some((name @ ("Int.le" | "Int.lt"), args)) if args.len() == 2 => {
                let (x, y) = (args[0].clone(), args[1].clone());
                let (l, r) = int_sides(&x, &y);
                let (lemma, l) = match name {
                    "Int.le" => ("Lin.pn_le", l),
                    _ => ("Lin.pn_lt", succ(l)),
                };
                let p = le_goal(st, &l, &r, &mut fresh)?;
                apps(konst(lemma), [x, y, p])
            }
            Some(("Eq", args)) if args.len() == 3 && is_int(args[0]) => {
                let (x, y) = (args[1].clone(), args[2].clone());
                let (l, r) = int_sides(&x, &y);
                let p = le_goal(st, &l, &r, &mut fresh)?;
                let q = le_goal(st, &r, &l, &mut fresh)?;
                let e = apps(konst("Nat.le_antisymm'"), [l, r, p, q]);
                apps(konst("Lin.pn_eq"), [x, y, e])
            }
            _ => return Err(GaveUp::NotImplied),
        },
    };
    Ok(Candidate::Tree(proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::tree::{app, bound, lam, nat};

    fn let_e(ty: c::TmTree, value: c::TmTree, body: c::TmTree) -> c::TmTree {
        c::TmTree::LetE {
            ty: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        }
    }

    #[test]
    fn only_reachable_rows_take_indices() {
        let mut p = Proof {
            env: var("env"),
            n: 0,
            rows: vec![],
            prefix: "$lin.1.",
        };
        let row = |i| var(&p.name(i));
        let last = row(4);
        // The dead row also references a dead predecessor. The last
        // row needs one predecessor in its type and one in its value.
        p.rows = vec![
            (nat_ty(), nat(1)),
            (nat_ty(), nat(2)),
            (nat_ty(), row(1)),
            (nat_ty(), row(0)),
            (row(3), lam(nat_ty(), row(0))),
        ];
        let expected = let_e(
            nat_ty(),
            nat(1),
            let_e(
                nat_ty(),
                bound(0),
                let_e(bound(0), lam(nat_ty(), bound(2)), bound(0)),
            ),
        );
        assert_eq!(p.close(last), Some(expected));
    }

    #[test]
    fn nested_shared_terms_are_bound_in_their_definitions() {
        let inner = app(var("f"), var("x"));
        let outer = app(var("g"), inner.clone());
        let unused = app(var("h"), var("y"));
        let body = lam(outer.clone(), app(outer.clone(), inner.clone()));
        let shared = vec![
            (inner.clone(), nat_ty()),
            (unused, nat_ty()),
            (outer, nat_ty()),
        ];
        let expected = let_e(
            nat_ty(),
            inner,
            let_e(
                nat_ty(),
                app(var("g"), bound(0)),
                lam(bound(0), app(bound(1), bound(2))),
            ),
        );
        assert_eq!(share_terms(body, shared), Some(expected));
    }

    #[test]
    fn both_encodings_check_and_the_compact_one_needs_its_actual_premises() {
        use super::super::search::{has_type, occurs, prop};
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        // 2*x + y <= 5 and 3 <= x. The second fact must be scaled by two.
        let left = apps(
            konst("Nat.add"),
            [apps(konst("Nat.mul"), [num(2), var("x")]), var("y")],
        );
        let mut locals = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
            ("a".into(), prop(st, &le(left.clone(), num(5)))),
            ("b".into(), prop(st, &le(num(3), var("x")))),
        ];
        let facts = vec![
            Fact::Le(left, num(5), var("a")),
            Fact::Le(num(3), var("x"), var("b")),
        ];
        let goal = prop(st, &false_ty());
        let compact = one_case(facts.clone(), &mut 0, None, true).unwrap();
        let canonical = one_case(facts, &mut 0, None, false).unwrap();
        assert!(occurs(&konst("Lin.scale_le"), &compact));
        assert!(!occurs(&konst("Lin.restate"), &compact));
        assert!(occurs(&konst("Lin.restate"), &canonical));
        for proof in [&compact, &canonical] {
            assert!(has_type(&k, st, &locals, proof, &goal));
        }
        locals[3].1 = prop(st, &le(num(2), var("x")));
        assert!(!has_type(&k, st, &locals, &compact, &goal));
    }

    #[test]
    fn parity_contradiction_keeps_the_checked_rounding_steps() {
        use super::super::search::{has_type, occurs, prop};
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let twice = apps(konst("Nat.mul"), [num(2), var("x")]);
        let locals = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("a".into(), prop(st, &le(twice.clone(), num(5)))),
            ("b".into(), prop(st, &le(num(5), twice.clone()))),
        ];
        let facts = vec![
            Fact::Le(twice.clone(), num(5), var("a")),
            Fact::Le(num(5), twice, var("b")),
        ];
        let proof = one_case(facts.clone(), &mut 0, None, true).unwrap();
        assert_eq!(proof, one_case(facts, &mut 0, None, false).unwrap());
        assert!(occurs(&konst("Lin.tighten"), &proof));
        let goal = prop(st, &false_ty());
        assert!(has_type(&k, st, &locals, &proof, &goal));
    }
}
