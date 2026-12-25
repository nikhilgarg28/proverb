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
//!
//! Terms are read and made in the store, so two terms are equal when their
//! ids are, and a part that a fact shares many times is one term: every walk
//! here remembers what it found at each id instead of unfolding the sharing.
//!
//! The search is untrusted: the proof is checked before
//! it is proposed, and again where the hole stands.

mod plan;
pub use plan::{PlanStore, Plans};

mod derivation;
mod direct;
mod share;

use super::binding;
use super::term::{self, Along, Tm, bind_var, bool_const, is_const, konst, tm};
use derivation::{Derivation, Step};
use std::collections::BTreeMap;
use std::rc::Rc;

use c::terms::{Terms, View, mk};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::{Inductive, Term};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Store, Sym};

/// The caps (`logic.hole.linear.facts`, `.split`, `.method`): set well
/// above what ordinary code needs.
const FACTS: usize = 64;
const ATOMS: usize = 64;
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
    NonLinear(Vec<Tm>),
    /// An elimination was inexact: refuting the case would need integer
    /// case splits.
    Inexact,
    /// Every elimination was exact: the facts do not imply the goal.
    NotImplied,
}

impl GaveUp {
    /// Whether a smaller step or a linear one could help. Otherwise the facts
    /// do not give the goal.
    pub(super) fn by_its_size_or_form(&self) -> bool {
        matches!(self, GaveUp::Cap(..) | GaveUp::NonLinear(_))
    }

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

fn num(st: &mut Store, n: impl ToString) -> Tm {
    mk::nat(st, n)
}

fn le(st: &mut Store, a: Tm, b: Tm) -> Tm {
    tm!(st, ["Nat.le" a b])
}

fn succ(st: &mut Store, a: Tm) -> Tm {
    tm!(st, ["Nat.succ" a])
}

fn add(st: &mut Store, a: Tm, b: Tm) -> Tm {
    tm!(st, ["Nat.add" a b])
}

/// `Eq.refl.{1} Bool b`: a decider's verdict, checked by computing.
fn decided(st: &mut Store, b: bool) -> Tm {
    let b = bool_const(st, b);
    tm!(st, ["Eq.refl" @[1] ["Bool"] b])
}

fn refl_nat(st: &mut Store, x: Tm) -> Tm {
    tm!(st, ["Eq.refl" @[1] ["Nat"] x])
}

/// The head constant of `t` and its arguments.
fn spine(st: &Store, t: Tm) -> Option<(&str, Vec<Tm>)> {
    term::spine(st, t).map(|(head, _, args)| (head, args))
}

/// The value of a numeral: a literal, or the value of an integer
/// constant's snapshot, `PSigma.fst (PSigma.mk n p)`, which is `n` by a
/// projection of a constructor (the kernel converts the two).
fn numeral(st: &Store, t: Tm) -> Option<Z> {
    match st.tm_view(t) {
        View::Nat { n } => return st.name(n).parse().ok(),
        View::Const { name, .. } => return (st.name(name) == "Nat.zero").then(Z::zero),
        View::App { .. } => {}
        _ => return None,
    }
    let (head, args) = spine(st, t)?;
    match (head, args.as_slice()) {
        ("PSigma.fst", [_, _, pair]) => match spine(st, *pair)? {
            ("PSigma.mk", inner) if inner.len() == 4 => numeral(st, inner[2]),
            _ => None,
        },
        ("Nat.succ", [n]) => Some(numeral(st, *n)? + 1),
        // a power of two at a numeral, as Core states a shift by a
        // constant count: the kernel computes it
        ("pow2", [e]) => power_of_two(st, *e),
        ("Lin.ipos" | "Lin.ineg", _) => match int_part_value(st, t)? {
            PartValue::Zero => Some(Z::zero()),
            PartValue::Of(a) => numeral(st, a),
            PartValue::Succ(a) => Some(numeral(st, a)? + 1),
        },
        _ => None,
    }
}

/// `2^e` at a numeral `e` under the cap.
fn power_of_two(st: &Store, e: Tm) -> Option<Z> {
    let e = u32::try_from(numeral(st, e)?).ok()?;
    (u64::from(e) <= BITS).then(|| num_traits::Pow::pow(Z::from(2), e))
}

fn is_nat(st: &Store, t: Tm) -> bool {
    is_const(st, t, "Nat")
}

fn is_int(st: &Store, t: Tm) -> bool {
    is_const(st, t, "Int")
}

fn is_bound_0(st: &Store, t: Tm) -> bool {
    st.tm_view(t) == View::Bound { i: 0 }
}

/// An `Int` `x` as two naturals, `x = pos - neg`: `Lin.ipos x` and
/// `Lin.ineg x`. They stay as written, so that every statement is the
/// lemmas' own: a part of a constructor or an integer constant's snapshot is
/// read as its value ([`numeral`], [`int_part_value`]), never rewritten.
fn int_parts(st: &mut Store, x: Tm) -> (Tm, Tm) {
    (tm!(st, ["Lin.ipos" x]), tm!(st, ["Lin.ineg" x]))
}

/// `x` itself, or the value of an integer constant's snapshot
/// `PSigma.fst (PSigma.mk x p)`.
fn int_value(st: &Store, x: Tm) -> Tm {
    match spine(st, x) {
        Some(("PSigma.fst", args))
            if args.len() == 3
                && is_int(st, args[0])
                && let Some(("PSigma.mk", inner)) = spine(st, args[2])
                && inner.len() == 4 =>
        {
            int_value(st, inner[2])
        }
        _ => x,
    }
}

/// The natural a part of an `Int` constructor is.
enum PartValue {
    Zero,
    Of(Tm),
    Succ(Tm),
}

impl PartValue {
    fn term(self, st: &mut Store) -> Tm {
        match self {
            PartValue::Zero => num(st, 0),
            PartValue::Of(a) => a,
            PartValue::Succ(a) => succ(st, a),
        }
    }
}

/// A part of an `Int` constructor, `Lin.ipos (Int.ofNat a)` and the rest:
/// the natural it is, which the kernel reaches by computing.
fn int_part_value(st: &Store, t: Tm) -> Option<PartValue> {
    let (part, args) = spine(st, t)?;
    let [x] = args[..] else {
        return None;
    };
    let (ctor, inner) = spine(st, int_value(st, x))?;
    let [a] = inner[..] else {
        return None;
    };
    match (part, ctor) {
        ("Lin.ipos", "Int.ofNat") => Some(PartValue::Of(a)),
        ("Lin.ipos", "Int.negSucc") | ("Lin.ineg", "Int.ofNat") => Some(PartValue::Zero),
        ("Lin.ineg", "Int.negSucc") => Some(PartValue::Succ(a)),
        _ => None,
    }
}

/// `pos a + neg b` and `pos b + neg a`: `a <= b` on `Int` is the first at
/// most the second on `Nat` (`Lin.le_pn`), and so on for `<` and `=`.
fn int_sides(st: &mut Store, a: Tm, b: Tm) -> (Tm, Tm) {
    let ((pa, na), (pb, nb)) = (int_parts(st, a), int_parts(st, b));
    (add(st, pa, nb), add(st, pb, na))
}

/// An equation `s = t` on `Nat` as its two `<=` facts.
fn eq_facts(st: &mut Store, s: Tm, t: Tm, e: Tm, out: &mut Vec<Fact>) {
    out.push(Fact::Le(s, t, tm!(st, ["Nat.le_of_eq'" s t e])));
    out.push(Fact::Le(t, s, tm!(st, ["Nat.ge_of_eq'" s t e])));
}

/// `fun j : Nat => if j == i0 then v0 else if .. else default`, by
/// `Bool.rec` on `Nat.beq`: the atoms (`env`) or coefficients of a row.
fn table(st: &mut Store, entries: &[(usize, Tm)], default: Tm) -> Tm {
    let motive = tm!(st, [fun["Bool"]["Nat"]]);
    let mut body = default;
    for (i, v) in entries.iter().rev() {
        let i = num(st, i);
        body = tm!(st, ["Bool.rec" @[1] motive body (*v) ["Nat.beq" {0} i]]);
    }
    tm!(st, [fun ["Nat"] body])
}

/// A term of `Nat` as a linear form, by its place in [`Atoms::exprs`].
type ExprId = usize;

struct Expr {
    term: Tm,
    kind: Kind,
}

/// Numerals, atoms, sums, `Nat.succ` and products with a numeral side.
enum Kind {
    Lit(Z),
    Atom(usize),
    Succ(ExprId),
    Add(ExprId, ExprId),
    /// `k * of`, or `of * k` when `right`.
    Mul {
        k: Tm,
        value: Z,
        of: ExprId,
        right: bool,
    },
}

/// The terms read so far, each once and after its parts, their atoms, and
/// the non-linear terms read as atoms.
#[derive(Default)]
struct Atoms {
    terms: Vec<Tm>,
    nonlinear: Vec<Tm>,
    /// The numerals written as terms other than literals.
    numerals: Vec<Tm>,
    exprs: Vec<Expr>,
    seen: FxMap<Tm, ExprId>,
}

impl Atoms {
    fn index(&mut self, t: Tm) -> Result<usize, GaveUp> {
        if let Some(i) = self.terms.iter().position(|a| *a == t) {
            return Ok(i);
        }
        if self.terms.len() >= ATOMS {
            return Err(GaveUp::Cap("atoms", ATOMS));
        }
        self.terms.push(t);
        Ok(self.terms.len() - 1)
    }

    fn read(&mut self, st: &Store, t: Tm) -> Result<ExprId, GaveUp> {
        if let Some(&e) = self.seen.get(&t) {
            return Ok(e);
        }
        let kind = self.kind(st, t)?;
        self.exprs.push(Expr { term: t, kind });
        self.seen.insert(t, self.exprs.len() - 1);
        Ok(self.exprs.len() - 1)
    }

    fn kind(&mut self, st: &Store, t: Tm) -> Result<Kind, GaveUp> {
        if let Some(v) = numeral(st, t) {
            if !share::trivial(st, t) {
                self.numerals.push(t);
            }
            return Ok(Kind::Lit(v));
        }
        let Some((head, args)) = spine(st, t) else {
            return Ok(Kind::Atom(self.index(t)?));
        };
        match (head, args.as_slice()) {
            ("Nat.succ", [a]) => Ok(Kind::Succ(self.read(st, *a)?)),
            ("Nat.add", [a, b]) => Ok(Kind::Add(self.read(st, *a)?, self.read(st, *b)?)),
            ("Nat.mul", [a, b]) => {
                let (k, value, of, right) = if let Some(k) = numeral(st, *a) {
                    (*a, k, *b, false)
                } else if let Some(k) = numeral(st, *b) {
                    (*b, k, *a, true)
                } else {
                    return self.nonlinear(st, t);
                };
                Ok(Kind::Mul {
                    k,
                    value,
                    of: self.read(st, of)?,
                    right,
                })
            }
            ("Nat.div" | "Nat.mod", _) => self.nonlinear(st, t),
            _ => Ok(Kind::Atom(self.index(t)?)),
        }
    }

    /// `t` as an atom that the error names if the goal is not proved, unless
    /// it is of numerals. An `Int` is divided by dividing its two parts,
    /// which is one quotient as written.
    fn nonlinear(&mut self, st: &Store, t: Tm) -> Result<Kind, GaveUp> {
        let named = spine(st, t).is_none_or(|(_, of)| {
            !of.iter().all(|&a| numeral(st, a).is_some())
                && !of
                    .first()
                    .is_some_and(|&a| matches!(spine(st, a), Some(("Lin.ineg", _))))
        });
        if named {
            self.nonlinear.push(t);
        }
        Ok(Kind::Atom(self.index(t)?))
    }

    /// The expression `e` as `Cert.E`, each part written once.
    fn data(&self, st: &mut Store, e: ExprId, done: &mut [Option<Tm>]) -> Tm {
        if let Some(t) = done[e] {
            return t;
        }
        let t = match &self.exprs[e].kind {
            Kind::Lit(v) => {
                let v = num(st, v.clone());
                tm!(st, ["Cert.E.lit" v])
            }
            Kind::Atom(i) => {
                let i = num(st, *i);
                tm!(st, ["Cert.E.atom" i])
            }
            Kind::Succ(a) => {
                let a = self.data(st, *a, done);
                tm!(st, ["Cert.E.succ" a])
            }
            Kind::Add(a, b) => {
                let (a, b) = (self.data(st, *a, done), self.data(st, *b, done));
                tm!(st, ["Cert.E.add" a b])
            }
            Kind::Mul { value, of, right, .. } => {
                let (k, a) = (num(st, value.clone()), self.data(st, *of, done));
                if *right {
                    tm!(st, ["Cert.E.mulr" a k])
                } else {
                    tm!(st, ["Cert.E.mul" k a])
                }
            }
        };
        done[e] = Some(t);
        t
    }

    /// The form of each expression read, or none where a number in it is
    /// over the cap.
    fn forms(&self) -> Vec<Option<Form>> {
        let n = self.terms.len();
        let mut forms: Vec<Option<Form>> = Vec::with_capacity(self.exprs.len());
        for e in &self.exprs {
            let form = e.kind.form(n, &forms).filter(|(c, k)| fits(c, k));
            forms.push(form);
        }
        forms
    }
}

/// Coefficients by atom and a constant.
type Form = (Vec<Z>, Z);

impl Kind {
    /// The form over `n` atoms, from the `forms` of the parts.
    fn form(&self, n: usize, forms: &[Option<Form>]) -> Option<Form> {
        Some(match self {
            Kind::Lit(v) => (vec![Z::zero(); n], v.clone()),
            Kind::Atom(i) => {
                let mut c = vec![Z::zero(); n];
                c[*i] = Z::one();
                (c, Z::zero())
            }
            Kind::Succ(a) => {
                let (c, k) = forms[*a].clone()?;
                (c, k + 1)
            }
            Kind::Add(a, b) => {
                let ((c, k), (d, m)) = (forms[*a].as_ref()?, forms[*b].as_ref()?);
                (c.iter().zip(d).map(|(x, y)| x + y).collect(), k + m)
            }
            Kind::Mul { value, of, .. } => {
                let (c, k) = forms[*of].as_ref()?;
                (c.iter().map(|x| x * value).collect(), k * value)
            }
        })
    }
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
#[derive(Clone, Copy)]
enum Fact {
    /// `s <= t` and its proof.
    Le(Tm, Tm, Tm),
    /// `!(s = t)` and its proof: a split.
    Ne(Tm, Tm, Tm),
}

/// A source inequality together with the two expressions read by the solver.
struct Input {
    left: ExprId,
    right: ExprId,
    lhs: Tm,
    rhs: Tm,
    proof: Tm,
}

/// Proof of `eval c + a <= eval d + b` and the four terms [c, a, d, b].
#[derive(Clone, Copy)]
struct Certificate(Tm, [Tm; 4]);

/// The canonical encoding names each intermediate row. The compact
/// encoding proves the final inequality directly, leaving rows empty.
struct Proof<'a> {
    env: Tm,
    /// The number of atoms, as a term.
    n: Tm,
    exprs: &'a [Expr],
    /// The normal form of each expression, once a row needs it.
    normal: Vec<Option<[Tm; 3]>>,
    rows: Vec<(Tm, Tm)>,
    prefix: &'a str,
}

impl<'a> Proof<'a> {
    fn new(st: &mut Store, env: Tm, atoms: &'a Atoms, prefix: &'a str) -> Self {
        Proof {
            env,
            n: num(st, atoms.terms.len()),
            exprs: &atoms.exprs,
            normal: vec![None; atoms.exprs.len()],
            rows: vec![],
            prefix,
        }
    }

    fn name(&self, id: usize) -> String {
        format!("{}r{id}", self.prefix)
    }

    fn side(&self, st: &mut Store, c: Tm, a: Tm) -> Tm {
        let sum = tm!(st, ["Lin.eval" (self.env) c (self.n)]);
        add(st, sum, a)
    }

    /// `t = Lin.eval env c n + a`: the coefficient and constant terms,
    /// and the proof, by the normal-form lemmas.
    fn nf(&mut self, st: &mut Store, e: ExprId) -> [Tm; 3] {
        if let Some(nf) = self.normal[e] {
            return nf;
        }
        let (env, n, exprs) = (self.env, self.n, self.exprs);
        let t = exprs[e].term;
        let nf = match exprs[e].kind {
            Kind::Lit(_) => {
                let c = konst(st, "Lin.zero");
                [c, t, tm!(st, ["Lin.nf_lit" env n t])]
            }
            Kind::Atom(i) => {
                let (i, yes, same) = (num(st, i), decided(st, true), refl_nat(st, t));
                [
                    tm!(st, ["Lin.unit" i]),
                    num(st, 0),
                    tm!(st, ["Lin.nf_atom" env n i t yes same]),
                ]
            }
            Kind::Succ(a) => {
                let [c, k, h] = self.nf(st, a);
                [
                    c,
                    succ(st, k),
                    tm!(st, ["Lin.nf_succ" env n (exprs[a].term) c k h]),
                ]
            }
            Kind::Add(a, b) => {
                let [c1, k1, h1] = self.nf(st, a);
                let [c2, k2, h2] = self.nf(st, b);
                let (t1, t2) = (exprs[a].term, exprs[b].term);
                [
                    tm!(st, ["Lin.add" c1 c2]),
                    add(st, k1, k2),
                    tm!(st, ["Lin.nf_add" env n t1 c1 k1 t2 c2 k2 h1 h2]),
                ]
            }
            Kind::Mul { k, of, right, .. } => {
                let [c, m, h] = self.nf(st, of);
                let t = exprs[of].term;
                let proof = if right {
                    tm!(st, ["Lin.nf_mul_r" env n t k c m h])
                } else {
                    tm!(st, ["Lin.nf_mul" env n k t c m h])
                };
                [tm!(st, ["Lin.scale" k c]), tm!(st, ["Nat.mul" k m]), proof]
            }
        };
        self.normal[e] = Some(nf);
        nf
    }

    /// The canonical statement terms of a row `e`, `r`:
    /// `Σ c x + a <= Σ d x + b` with `c`, `d` the positive and negative
    /// parts of `e` and `b - a = r`.
    fn terms(st: &mut Store, Row { e, r, .. }: &Row) -> [Tm; 4] {
        let zero = num(st, 0);
        let mut part = |keep: fn(&Z) -> bool| {
            let entries: Vec<(usize, Tm)> = e
                .iter()
                .enumerate()
                .filter(|(_, v)| keep(v))
                .map(|(j, v)| (j, num(st, v.abs())))
                .collect();
            table(st, &entries, zero)
        };
        let (c, d) = (part(Z::is_positive), part(Z::is_negative));
        let r_abs = num(st, r.abs());
        if r.is_negative() {
            [c, r_abs, d, zero]
        } else {
            [c, zero, d, r_abs]
        }
    }

    fn row_ty(&self, st: &mut Store, [c, a, d, b]: [Tm; 4]) -> Tm {
        let (s, t) = (self.side(st, c, a), self.side(st, d, b));
        le(st, s, t)
    }

    /// Give the inequality its canonical coefficients and constant by `Lin.restate`.
    fn restate(
        &mut self,
        st: &mut Store,
        Certificate(proof, [c, a, d, b]): Certificate,
        row: &Row,
    ) {
        let to @ [c2, a2, d2, b2] = Self::terms(st, row);
        let yes = decided(st, true);
        let value = tm!(st, ["Lin.restate" (self.env) (self.n) c a d b c2 a2 d2 b2 yes yes proof]);
        let ty = self.row_ty(st, to);
        self.rows.push((ty, value));
    }

    fn fact(&mut self, st: &mut Store, input: &Input) -> Certificate {
        let [c, a, hl] = self.nf(st, input.left);
        let [d, b, hr] = self.nf(st, input.right);
        let proof = tm!(st, ["Lin.le_nf" (self.env) (self.n) (input.lhs) (input.rhs) c a d b hl hr (input.proof)]);
        Certificate(proof, [c, a, d, b])
    }

    fn named(&self, st: &mut Store, row: &Row) -> Certificate {
        Certificate(mk::var(st, &self.name(row.id)), Self::terms(st, row))
    }

    fn scaled(&self, st: &mut Store, cert: Certificate, k: &Z) -> Certificate {
        if k.is_one() {
            return cert;
        }
        let Certificate(h, [c, a, d, b]) = cert;
        let k = num(st, k);
        Certificate(
            tm!(st, ["Lin.scale_le" (self.env) (self.n) k c a d b h]),
            [
                tm!(st, ["Lin.scale" k c]),
                tm!(st, ["Nat.mul" k a]),
                tm!(st, ["Lin.scale" k d]),
                tm!(st, ["Nat.mul" k b]),
            ],
        )
    }

    fn sum(&self, st: &mut Store, x: Certificate, y: Certificate) -> Certificate {
        let Certificate(px, [c, a, d, b]) = x;
        let Certificate(py, [c2, a2, d2, b2]) = y;
        Certificate(
            tm!(st, ["Lin.sum" (self.env) (self.n) c a d b c2 a2 d2 b2 px py]),
            [
                tm!(st, ["Lin.add" c c2]),
                add(st, a, a2),
                tm!(st, ["Lin.add" d d2]),
                add(st, b, b2),
            ],
        )
    }

    /// A row with coefficients sharing a factor `g > 1`, divided by it,
    /// its constant rounded down (`Lin.tighten`).
    fn tighten(&mut self, st: &mut Store, row: &Row, g: &Z, divided: &Row) {
        let [c, a, d, b] = Self::terms(st, row);
        let to @ [c2, p, d2, q] = Self::terms(st, divided);
        let (yes, no) = (decided(st, true), decided(st, false));
        let (g, h) = (num(st, g), mk::var(st, &self.name(row.id)));
        let value = tm!(st, ["Lin.tighten" (self.env) (self.n) g c a d b c2 d2 p q yes yes no h]);
        let ty = self.row_ty(st, to);
        self.rows.push((ty, value));
    }

    /// `False` from a row with no negative coefficient and `r < 0`.
    fn farkas(&self, st: &mut Store, Certificate(h, [c, a, d, b]): Certificate) -> Tm {
        let yes = decided(st, true);
        tm!(st, ["Lin.farkas" (self.env) (self.n) c a d b yes yes h])
    }

    /// Each sum mentions the coefficient terms of both children. Halving
    /// the slice keeps their nesting logarithmic even for a long chain.
    fn balanced(&mut self, st: &mut Store, inputs: &[Input], terms: &[(usize, Z)]) -> Certificate {
        debug_assert!(!terms.is_empty());
        if let [(i, weight)] = terms {
            let fact = self.fact(st, &inputs[*i]);
            return self.scaled(st, fact, weight);
        }
        let (left, right) = terms.split_at(terms.len() / 2);
        let (left, right) = (
            self.balanced(st, inputs, left),
            self.balanced(st, inputs, right),
        );
        self.sum(st, left, right)
    }

    /// Recreate the original let-bound proof when the derivation uses a
    /// cut or the combined multipliers exceed the compact encoding's budget.
    fn canonical_proof(
        mut self,
        st: &mut Store,
        inputs: &[Input],
        plan: &Derivation,
        last: &Row,
    ) -> Option<Tm> {
        for (row, step) in &plan.steps[..=last.id] {
            debug_assert_eq!(row.id, self.rows.len());
            match step {
                Step::Input { .. } => {
                    let fact = self.fact(st, &inputs[row.id]);
                    self.restate(st, fact, row);
                }
                Step::Sum { left, right } => {
                    let [x, y] = [left, right].map(|(id, k)| {
                        let named = self.named(st, &plan.steps[*id].0);
                        self.scaled(st, named, k)
                    });
                    let sum = self.sum(st, x, y);
                    self.restate(st, sum, row);
                }
                Step::Tighten { source, divisor } => {
                    self.tighten(st, &plan.steps[*source].0, divisor, row)
                }
            }
        }
        let last = self.named(st, last);
        let body = self.farkas(st, last);
        self.close(st, body)
    }

    /// `body` under the `let`s of the rows it uses. A row can only mention
    /// earlier rows.
    fn close(self, st: &mut Store, body: Tm) -> Option<Tm> {
        let defs: Vec<_> = (self.rows.iter().enumerate())
            .map(|(i, &(ty, value))| (self.name(i), ty, value))
            .collect();
        term::lets(st, body, &defs)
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
        if rows.len() > ROWS {
            return Err(GaveUp::Cap("rows", ROWS));
        }
        // Omega's equality step: an equality (`e <= r` and `-e <= -r`)
        // with a unit coefficient eliminates its atom exactly. The atom the
        // fewest rows name goes first: of `x1 = a + b, x2 = x1 + a` that is
        // `x2`, and the others keep their unit coefficients, where `a` first
        // would leave `x2 = 2 * x1 - b`.
        let mut named = vec![0usize; n];
        for row in &rows {
            for (count, v) in named.iter_mut().zip(&row.e) {
                *count += usize::from(!v.is_zero());
            }
        }
        let equality = (rows.iter().enumerate())
            .filter_map(|(i, x)| {
                let units = (0..n).filter(|&j| x.e[j].magnitude().is_one());
                let j = units.min_by_key(|&j| named[j])?;
                let opposite = -&x.r;
                let k = rows
                    .iter()
                    .position(|y| y.r == opposite && y.e.iter().zip(&x.e).all(|(a, b)| *a == -b))?;
                Some((i, k, j))
            })
            .min_by_key(|&(.., j)| named[j]);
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
                if next.len() > ROWS {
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
/// proofs) and `!(s = t)`. A range (`uW.fits s`) states one too.
fn comparisons(st: &mut Store, h: Tm, prop: Tm) -> Vec<Fact> {
    let mut out = vec![];
    let refuted = term::negation(st, prop);
    let no = refuted.is_some();
    // a range the prelude names: that a const parameter fits `usize`
    if !no
        && let View::App { f, a } = st.tm_view(prop)
        && let Some(bound) = unsigned_range_bound(st, f)
    {
        return vec![Fact::Le(a, bound, h)];
    }
    let Some((head, args)) = spine(st, refuted.unwrap_or(prop)) else {
        return out;
    };
    match (head, args.as_slice(), no) {
        ("Nat.le", &[s, t], true) => {
            let above = succ(st, t);
            out.push(Fact::Le(above, s, tm!(st, ["Lin.not_le" s t h])));
        }
        ("Nat.le", &[s, t], false) => out.push(Fact::Le(s, t, h)),
        ("Eq", &[ty, s, t], true) if is_nat(st, ty) => out.push(Fact::Ne(s, t, h)),
        ("Eq", &[ty, s, t], false) if is_nat(st, ty) => eq_facts(st, s, t, h, &mut out),
        // The same on `Int`, by its parts.
        ("Int.le", &[a, b], true) => {
            let (l, r) = int_sides(st, a, b);
            let above = succ(st, r);
            out.push(Fact::Le(above, l, tm!(st, ["Lin.not_le_pn" a b h])));
        }
        ("Int.lt", &[a, b], true) => {
            let (l, r) = int_sides(st, a, b);
            out.push(Fact::Le(r, l, tm!(st, ["Lin.not_lt_pn" a b h])));
        }
        ("Int.le", &[a, b], false) => {
            let (l, r) = int_sides(st, a, b);
            out.push(Fact::Le(l, r, tm!(st, ["Lin.le_pn" a b h])));
        }
        ("Int.lt", &[a, b], false) => {
            let (l, r) = int_sides(st, a, b);
            let above = succ(st, l);
            out.push(Fact::Le(above, r, tm!(st, ["Lin.lt_pn" a b h])));
        }
        ("Eq", &[ty, a, b], _) if is_int(st, ty) => {
            let (l, r) = int_sides(st, a, b);
            if no {
                out.push(Fact::Ne(l, r, tm!(st, ["Lin.ne_pn" a b h])));
            } else {
                let e = tm!(st, ["Lin.eq_pn" a b h]);
                eq_facts(st, l, r, e, &mut out);
            }
        }
        _ => {}
    }
    out
}

/// A comparison in scope: what it states (an equation is two `<=`), and
/// the atoms it is reached from.
struct Premise {
    states: Vec<Fact>,
    atoms: Vec<Tm>,
}

/// What an atom brings by itself.
struct Own {
    facts: Vec<Fact>,
    /// The atoms of the facts, and those the atom is split over.
    atoms: Vec<Tm>,
}

/// The scope of one goal as `linear` reads it, and what it has read: each
/// term's normal reading and its atoms.
struct Scope<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [(String, c::LogicalTy)],
    normal: FxMap<Tm, Tm>,
    atoms: FxMap<Tm, Rc<[Tm]>>,
    own: FxMap<Tm, Rc<Own>>,
    /// The comparisons in scope, once a goal needs them.
    premises: Option<Rc<[Premise]>>,
    /// By index, a premise that a refutation left out: nothing it names was
    /// reached.
    left: Vec<bool>,
    /// Every atom that a refutation reached.
    reached: Reached,
}

/// Atoms in the order they are reached.
#[derive(Default)]
struct Reached {
    order: Vec<Tm>,
    seen: FxMap<Tm, ()>,
}

impl Reached {
    fn note(&mut self, atoms: &[Tm]) {
        for a in atoms {
            if self.seen.insert(*a, ()).is_none() {
                self.order.push(*a);
            }
        }
    }

    fn any(&self, atoms: &[Tm]) -> bool {
        atoms.iter().any(|a| self.seen.contains_key(a))
    }
}

impl<'a, 'k> Scope<'a, 'k> {
    fn new(k: &'a c::kernel::Kernel<'k>, l: &'a [(String, c::LogicalTy)]) -> Self {
        Scope {
            k,
            l,
            normal: FxMap::default(),
            atoms: FxMap::default(),
            own: FxMap::default(),
            premises: None,
            left: vec![],
            reached: Reached::default(),
        }
    }

    /// The atoms a term mentions, read without adding them: none where it
    /// has more than the cap.
    fn atoms_of(&mut self, st: &Store, t: Tm) -> Rc<[Tm]> {
        if let Some(atoms) = self.atoms.get(&t) {
            return Rc::clone(atoms);
        }
        let mut scratch = Atoms::default();
        let atoms: Rc<[Tm]> = match scratch.read(st, t) {
            Ok(_) => scratch.terms.into(),
            Err(_) => Rc::new([]),
        };
        self.atoms.insert(t, Rc::clone(&atoms));
        atoms
    }

    fn fact_atoms(&mut self, st: &Store, f: Fact) -> Vec<Tm> {
        let (Fact::Le(s, t, _) | Fact::Ne(s, t, _)) = f;
        let mut out = self.atoms_of(st, s).to_vec();
        for a in self.atoms_of(st, t).iter() {
            if !out.contains(a) {
                out.push(*a);
            }
        }
        out
    }

    fn premises(&mut self, st: &mut Store) -> Rc<[Premise]> {
        if let Some(found) = &self.premises {
            return Rc::clone(found);
        }
        let mut found = vec![];
        for (h, p) in super::search::facts_in_scope(self.k, st, self.l) {
            let mut states = comparisons(st, h, p);
            if states.is_empty() {
                continue;
            }
            let mut atoms = Reached::default();
            for f in &mut states {
                *f = self.normal_fact(st, *f);
                atoms.note(&self.fact_atoms(st, *f));
            }
            let atoms = atoms.order;
            found.push(Premise { states, atoms });
        }
        self.left = vec![false; found.len()];
        let found: Rc<[Premise]> = found.into();
        self.premises = Some(Rc::clone(&found));
        found
    }

    /// Lets each premise left out be reached also from what its atoms stand
    /// for: with `q := v + 1` or `q := v / 2`, a fact about `q` from `v`.
    /// Whether that reaches one more premise.
    fn follow(&mut self, st: &mut Store) -> bool {
        // A goal that is no comparison reads no premise.
        let Some(premises) = self.premises.clone() else {
            return false;
        };
        let mut more = false;
        let mut found = vec![];
        for (i, premise) in premises.iter().enumerate() {
            let mut atoms = Reached::default();
            atoms.note(&premise.atoms);
            if self.left[i] {
                let mut done = 0;
                while done < atoms.order.len() {
                    let own = self.own(st, atoms.order[done]);
                    done += 1;
                    atoms.note(&own.atoms);
                }
                more |= self.reached.any(&atoms.order);
            }
            found.push(Premise {
                states: premise.states.clone(),
                atoms: atoms.order,
            });
        }
        self.premises = Some(found.into());
        more
    }

    /// An atom's own facts: an integer snapshot's bound (`PSigma.snd`), the
    /// equation of a defined variable, `to_nat(a - b) + b = a` where
    /// `b <= a`, a quotient's facts, and the equations of an `Int` term's
    /// parts ([`int_facts`]).
    fn own(&mut self, st: &mut Store, a: Tm) -> Rc<Own> {
        if let Some(own) = self.own.get(&a) {
            return Rc::clone(own);
        }
        let mut facts = vec![];
        let mut atoms = Reached::default();
        match spine(st, a) {
            Some(("Lin.ipos" | "Lin.ineg", args)) if args.len() == 1 => {
                let x = args[0];
                int_facts(st, x, &mut facts);
                if let Some(value) = self.definition(st, x) {
                    let ((px, nx), (pv, nv)) = (int_parts(st, x), int_parts(st, value));
                    for (part, value) in [(px, pv), (nx, nv)] {
                        let refl = refl_nat(st, part);
                        eq_facts(st, part, value, refl, &mut facts);
                    }
                }
            }
            // A subtraction is split later over its operands: their atoms
            // are reached too, with their own facts.
            Some(("Nat.sub", args)) => {
                for x in args {
                    atoms.note(&self.atoms_of(st, x));
                }
            }
            _ => {
                self.nat_facts(st, a, &mut facts);
                quotient_facts(st, a, &mut facts);
            }
        }
        for f in &facts {
            atoms.note(&self.fact_atoms(st, *f));
        }
        let atoms = atoms.order;
        let own = Rc::new(Own { facts, atoms });
        self.own.insert(a, Rc::clone(&own));
        own
    }

    /// The facts reached from `start`'s atoms over the comparisons in scope,
    /// and each reached atom's own facts ([`Self::own`]), until no new atom
    /// is reached.
    fn reach(&mut self, st: &mut Store, start: Vec<Fact>) -> Result<Vec<Fact>, GaveUp> {
        let premises = self.premises(st);
        let mut reached = Reached::default();
        let mut taken: Vec<Fact> = vec![];
        for f in start {
            reached.note(&self.fact_atoms(st, f));
            taken.push(f);
        }
        // A goal with no atoms (`False`) reaches every comparison in scope.
        if reached.order.is_empty() {
            for premise in premises.iter() {
                reached.note(&premise.atoms);
            }
        }
        // The limit counts facts in scope. What an atom brings by itself is
        // bounded by the limit on atoms.
        let mut considered = 0;
        let mut rest: Vec<usize> = (0..premises.len()).collect();
        let mut done = 0;
        let mut ints: Vec<Tm> = vec![];
        loop {
            loop {
                let mut changed = false;
                let mut left = vec![];
                for i in rest {
                    let premise = &premises[i];
                    if reached.any(&premise.atoms) {
                        if considered == FACTS {
                            return Err(GaveUp::Cap("facts", FACTS));
                        }
                        considered += 1;
                        reached.note(&premise.atoms);
                        taken.extend(&premise.states);
                        changed = true;
                    } else {
                        left.push(i);
                    }
                }
                rest = left;
                if !changed {
                    break;
                }
            }
            if done == reached.order.len() {
                break;
            }
            // Each newly reached atom's own facts.
            while done < reached.order.len() {
                let a = reached.order[done];
                done += 1;
                // Both parts of an `Int` term have the same facts.
                if let Some(("Lin.ipos" | "Lin.ineg", args)) = spine(st, a) {
                    if ints.contains(&args[0]) {
                        continue;
                    }
                    ints.push(args[0]);
                }
                let own = self.own(st, a);
                reached.note(&own.atoms);
                taken.extend(&own.facts);
            }
        }
        for i in rest {
            self.left[i] = true;
        }
        self.reached.note(&reached.order);
        Ok(taken)
    }

    /// The facts of the problem that starts from `start`.
    fn facts_for(&mut self, st: &mut Store, start: Vec<Fact>) -> Result<Vec<Fact>, GaveUp> {
        let mut facts = self.reach(st, start)?;
        for f in &mut facts {
            *f = self.normal_fact(st, *f);
        }
        let powers = powers(st, &facts);
        facts.extend(powers);
        Ok(facts)
    }

    /// `t` read as the kernel reads it: a field of a snapshot as the kernel's
    /// projection of it ([`c::kernel::Kernel::as_read`]), and every field of a
    /// value written out as that field, inside out (`projected`). The kernel
    /// computes `t` to it, so a fact or goal read this way has the same proof
    /// (`core.model`), and atoms that differ only so are one atom.
    fn normal(&mut self, st: &mut Store, t: Tm) -> Tm {
        if let Some(&r) = self.normal.get(&t) {
            return r;
        }
        let r = match st.tm_view(t) {
            View::App { f, a } => {
                let f = self.normal(st, f);
                let a = self.normal(st, a);
                // A redex reads as what it reduces to, so that one value is
                // one atom however a contract instantiated it:
                // `(fun x => model x) v` is the model of `v`.
                if let View::Lam { body, .. } = st.tm_view(f) {
                    let t = c::terms::instantiate(st, body, a);
                    self.normal(st, t)
                } else {
                    let t = mk::app(st, f, a);
                    self.computed(st, t)
                }
            }
            // A field, a snapshot type and a function (a model function, as
            // a contract writes it) read as the kernel reads them
            // (`core.model`): the kernel computes each to that form, so
            // atoms that differ only so are one atom. So does a model that
            // is a number, as a generic contract writes it: a goal states
            // the number itself. Any other model stays as written: the
            // facts in scope state models so, and the kernel's form of one
            // unfolds the fields under it.
            View::Field { .. } | View::ShapeTy { .. } | View::Lam { .. } => self.read(st, t),
            View::Model { r, .. } if is_const(st, r, "Nat") => self.read(st, t),
            // A variable defined as another one, as a captured local is, is
            // that one: the kernel reads it so (zeta), and facts about either
            // name one atom.
            View::Var { x } => match alias(st, self.l, x) {
                Some(y) => self.normal(st, y),
                None => t,
            },
            _ => t,
        };
        self.normal.insert(t, r);
        r
    }

    /// [`Self::normal`] of `t` as the kernel reads it, or `t` when the
    /// kernel reads it as it is.
    fn read(&mut self, st: &mut Store, t: Tm) -> Tm {
        match self.k.as_read(st, self.l, &t) {
            Some(r) if r != t => self.normal(st, r),
            _ => t,
        }
    }

    /// The application `t` of normal parts, its own projection or public
    /// power of two computed.
    fn computed(&mut self, st: &mut Store, t: Tm) -> Tm {
        // ops.by.prop allows pow2 at a numeral, including the public std
        // wrapper. Its name only selects a candidate. Require conversion in
        // this context, without opening arbitrary client definitions.
        if let View::App { f, a } = st.tm_view(t)
            && is_const(st, f, "foundation::logical::pow2")
            && let Some(value) = power_of_two(st, a)
        {
            let value = num(st, value);
            if self.k.same(st, self.l, &t, &value) {
                return value;
            }
        }
        match projected(self.k, st, t).or_else(|| self.model_field(st, t)) {
            Some(u) => self.normal(st, u),
            None => t,
        }
    }

    /// A field of a value's model, `model(x).f` as a contract writes it, as
    /// the kernel reads it: that field of `x` itself, which a goal can state
    /// directly. `None` where the model of `x` is not written out there, as
    /// for an enum.
    fn model_field(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        let (f, a) = term::app(st, t)?;
        if !matches!(st.tm_view(a), View::Model { .. })
            || !term::head_const(st, f)?.ends_with(".rec")
        {
            return None;
        }
        let model = self.read(st, a);
        let field = mk::app(st, f, model);
        projected(self.k, st, field)
    }

    fn normal_fact(&mut self, st: &mut Store, f: Fact) -> Fact {
        match f {
            Fact::Le(a, b, h) => Fact::Le(self.normal(st, a), self.normal(st, b), h),
            Fact::Ne(a, b, h) => Fact::Ne(self.normal(st, a), self.normal(st, b), h),
        }
    }

    /// The value the variable `t` is defined as (`core.ctx`).
    fn defined(&self, st: &Store, t: Tm) -> Option<Tm> {
        match c::kernel::lookup(self.l, mk::as_var(st, t)?)? {
            c::LogicalTy::Defined { value, .. } => Some(*value),
            _ => None,
        }
    }

    /// What a defined variable `x := v`, the number `PSigma.fst x` or a field
    /// of its model, `rec .. x`, is by the definition (`core.ctx`): `v`, or
    /// the number or the field of `v`, as the kernel reduces it (`Eq.refl`)
    /// and written as the facts write it ([`Self::normal`]). A range's end
    /// is a field of the range a loop starts from.
    fn definition(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        if let Some(value) = self.defined(st, t) {
            return Some(self.normal(st, value));
        }
        let (head, args) = spine(st, t)?;
        let (number, field) = (head == "PSigma.fst", head.ends_with(".rec"));
        if !number && !field {
            return None;
        }
        let value = self.defined(st, *args.last()?)?;
        let value = number
            .then(|| snapshot_number(st, value))
            .flatten()
            .or_else(|| self.k.reduce_head(st, self.l, &t))?;
        Some(self.normal(st, value))
    }

    /// A `Nat` atom's own facts: an integer snapshot's bound and that of a
    /// const parameter, what the
    /// natural of an `Int` is ([`to_nat_facts`]), and the model of a defined
    /// variable (`core.ctx`) equal to that of its value, one definition at a
    /// time (`Eq.refl`: the kernel unfolds the definition).
    fn nat_facts(&mut self, st: &mut Store, a: Tm, taken: &mut Vec<Fact>) {
        let same = |st: &mut Store, value: Tm, taken: &mut Vec<Fact>| {
            let refl = refl_nat(st, a);
            eq_facts(st, a, value, refl, taken);
        };
        if let Some(value) = self.definition(st, a) {
            same(st, value, taken);
        }
        if let View::Var { x } = st.tm_view(a) {
            let name = st.name(x).to_owned();
            if let Some((fits, range)) = self.k.const_param_fits(st, &name)
                && let Some(bound) = unsigned_range_bound(st, range)
            {
                taken.push(Fact::Le(a, bound, fits));
            }
            return;
        }
        let Some((head, args)) = spine(st, a) else {
            return;
        };
        let fst = head == "PSigma.fst";
        let to_nat = head == "Int.toNat";
        if fst && let [ty, fam, r] = args[..] {
            if let Some(bound) = unsigned_range_bound(st, fam) {
                let snd = second(st, a, [ty, fam, r]);
                taken.push(Fact::Le(a, bound, snd));
            }
            // A snapshot made of a value, `PSigma.fst (PSigma.mk x p)`, is `x`
            // (a projection of a constructor: `Eq.refl`).
            if numeral(st, a).is_none()
                && let Some(x) = snapshot_number(st, r)
            {
                same(st, x, taken);
            }
        }
        sequence_length_facts(st, a, taken);
        if to_nat && let [x, h] = args[..] {
            to_nat_facts(st, a, x, h, taken);
        }
    }
}

/// What `a`, the natural `to_nat(x)` that `h : 0 <= x` makes of an `Int`, is
/// by its own proof, with nothing looked up in the scope. The part of `x`
/// below `0` is `0`, by the cases of `x`, and `a` is the other part, by
/// computing. For a difference `m - s` of naturals the two are stated as one
/// equation, `a + s = m`.
fn to_nat_facts(st: &mut Store, a: Tm, x: Tm, h: Tm, out: &mut Vec<Fact>) {
    let (pos, neg) = int_parts(st, x);
    let (nat, zero) = (konst(st, "Nat"), num(st, 0));
    let whole = tm!(st, ["Int.le" ["Int.ofNat" zero] {0}]);
    let none = tm!(st, ["Eq" @[1] nat ["Lin.ineg" {1}] zero]);
    let below = tm!(st, ["Eq" @[1] nat ["Lin.ineg" ["Int.negSucc" {1}]] zero]);
    let no_neg = tm!(st, ["Int.rec" @[0]
        [fun ["Int"] [pi whole none]]
        [fun nat [fun ["Int.le" ["Int.ofNat" zero] ["Int.ofNat" {0}]] ["Eq.refl" @[1] nat zero]]]
        [fun nat [fun ["Int.le" ["Int.ofNat" zero] ["Int.negSucc" {0}]]
            ["False.elim" @[0] below {0}]]]
        x h]);
    if let Some(("Int.subNatNat", parts)) = spine(st, x)
        && let [m, s] = parts[..]
    {
        // `pos + s = m + neg`, and `neg` is `0`
        let sum = add(st, a, s);
        let body = tm!(st, ["Eq" @[1] nat sum ["Nat.add" m {1}]]);
        let split = tm!(st, ["Lin.subNatNat_pn" m s]);
        let eq = Along::new(nat, neg, zero, no_neg).forward(st, body, split);
        eq_facts(st, sum, m, eq, out);
        return;
    }
    let refl = refl_nat(st, a);
    eq_facts(st, a, pos, refl, out);
    eq_facts(st, neg, zero, no_neg, out);
}

/// `PSigma.snd` at the universes and the arguments of `fst`, a
/// `PSigma.fst` of `args`.
fn second(st: &mut Store, fst: Tm, args: [Tm; 3]) -> Tm {
    let View::Const { levels, .. } = st.tm_view(term::head(st, fst)) else {
        unreachable!("the head of a projection is its constant")
    };
    let name = st.sym("PSigma.snd");
    let snd = st.tm(View::Const { name, levels });
    mk::apps(st, snd, args)
}

/// A quotient or remainder by a positive numeral, `a / m` or `a % m` (a
/// shift by a constant count divides by a power of two): `a % m < m` and
/// `a = a / m * m + a % m`, by the prelude's `Nat.mod_lt` and
/// `Nat.div_mod_eq` (`logic.hole.linear.facts`).
fn quotient_facts(st: &mut Store, a: Tm, own: &mut Vec<Fact>) {
    let Some(("Nat.div" | "Nat.mod", args)) = spine(st, a) else {
        return;
    };
    let [x, m] = args[..] else {
        return;
    };
    if !numeral(st, m).is_some_and(|m| m > Z::zero()) {
        return;
    }
    for (prop, proof) in super::quotient::gives_positive(st, x, m) {
        own.extend(comparisons(st, proof, prop));
    }
}

/// `t` one projection step on: `fst (mk x y)` is `x` and `snd (mk x y)` is
/// `y`, and a recursor at a constructor of an inductive type of the program
/// is that constructor's case at its fields (iota, which the kernel's
/// conversion confirms).
/// `None` for a constructor with a field of the type itself, whose case
/// also takes the recursor there.
pub(super) fn projected(k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm) -> Option<Tm> {
    let (head, args) = spine(st, t)?;
    let major = *args.last()?;
    let (inner, inner_args) = spine(st, major)?;
    if let Some(part) = ["PSigma.fst", "PSigma.snd"].iter().position(|p| *p == head) {
        return (inner == "PSigma.mk" && inner_args.len() == 4).then(|| inner_args[2 + part]);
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
    let mut case = args[params + 1 + j];
    for field in &inner_args[params..] {
        let View::Lam { body, .. } = st.tm_view(case) else {
            return None;
        };
        case = c::terms::instantiate(st, body, *field);
    }
    Some(case)
}

/// What the variable `x` is defined as, where its definition is a path:
/// a variable or a field of one, as a pattern's binders are.
fn alias(st: &Store, l: &[(String, c::LogicalTy)], x: Sym) -> Option<Tm> {
    let x = st.name(x);
    let (_, a) = l.iter().rev().find(|(y, _)| y == x)?;
    let c::LogicalTy::Defined { value, .. } = a else {
        return None;
    };
    let mut p = *value;
    while let View::Field { t, .. } = st.tm_view(p) {
        p = t;
    }
    mk::as_var(st, p).map(|_| *value)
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

/// The number of a snapshot written as a pair, `PSigma.mk _ _ n p`, as
/// written: a defined variable's value (`core.ctx`) keeps its operation
/// (`Nat.sub x 1`) rather than the kernel's normal form of it.
fn snapshot_number(st: &Store, t: Tm) -> Option<Tm> {
    match spine(st, t) {
        Some(("PSigma.mk", args)) if args.len() == 4 => Some(args[2]),
        _ => None,
    }
}

/// A sequence snapshot's length, `len E (PSigma.fst (List E) R s)`: what
/// `R` proves of it by `PSigma.snd`. A slice's `R` is
/// `fun l => uW.fits (len E l)`, a range; an array's is
/// `fun l => len E l = n`, its length.
fn sequence_length_facts(st: &mut Store, a: Tm, out: &mut Vec<Fact>) {
    let Some(("List.length", args)) = spine(st, a) else {
        return;
    };
    let [_, s] = args[..] else { return };
    let Some(("PSigma.fst", fst)) = spine(st, s) else {
        return;
    };
    let [ty, fam, r] = fst[..] else { return };
    let View::Lam { body, .. } = st.tm_view(fam) else {
        return;
    };
    let of_bound = |st: &Store, t: Tm| {
        matches!(spine(st, t), Some(("List.length", xs))
            if matches!(xs[..], [_, l] if is_bound_0(st, l)))
    };
    match st.tm_view(body) {
        View::App { f: fits, a: len } if of_bound(st, len) => {
            if let Some(bound) = unsigned_range_bound(st, fits) {
                let snd = second(st, s, [ty, fam, r]);
                out.push(Fact::Le(a, bound, snd));
            }
        }
        _ => {
            if let Some(("Eq", eq)) = spine(st, body)
                && let [_, len, n] = eq[..]
                && of_bound(st, len)
                && !term::has_loose(st, n)
            {
                let snd = second(st, s, [ty, fam, r]);
                eq_facts(st, a, n, snd, out);
            }
        }
    }
}

/// The facts of an `Int` term `x`'s parts (`Lin.*_pn`): a sum's,
/// difference's, negation's, multiple's, quotient's and remainder's by a
/// numeral are equations of its operands' parts; `m - n` of naturals', of
/// `m` and `n`; a signed snapshot's are its bound (`Lin.mag_pos`,
/// `Lin.mag_neg`).
fn int_facts(st: &mut Store, x: Tm, out: &mut Vec<Fact>) {
    let (px, nx) = int_parts(st, x);
    // A constructor's parts are naturals by computing (`Eq.refl`).
    for part in [px, nx] {
        if numeral(st, part).is_none()
            && let Some(v) = int_part_value(st, part)
        {
            let v = v.term(st);
            let refl = refl_nat(st, v);
            eq_facts(st, part, v, refl, out);
        }
    }
    let Some((head, args)) = spine(st, x) else {
        return;
    };
    match (head, args.as_slice()) {
        ("Int.add", &[a, b]) => {
            let ((pa, na), (pb, nb)) = (int_parts(st, a), int_parts(st, b));
            let (left, right) = (add(st, na, nb), add(st, pa, pb));
            let (left, right) = (add(st, px, left), add(st, right, nx));
            let h = tm!(st, ["Lin.add_pn" a b]);
            eq_facts(st, left, right, h, out);
        }
        ("Int.sub", &[a, b]) => {
            let ((pa, na), (pb, nb)) = (int_parts(st, a), int_parts(st, b));
            let (left, right) = (add(st, na, pb), add(st, pa, nb));
            let (left, right) = (add(st, px, left), add(st, right, nx));
            let h = tm!(st, ["Lin.sub_pn" a b]);
            eq_facts(st, left, right, h, out);
        }
        ("Int.neg", &[a]) => {
            let (pa, na) = int_parts(st, a);
            let h = tm!(st, ["Lin.negate_pos" a]);
            eq_facts(st, px, na, h, out);
            let h = tm!(st, ["Lin.negate_neg" a]);
            eq_facts(st, nx, pa, h, out);
        }
        ("Int.mul", &[a, b]) => {
            let (k, t, [lp, ln]) = match (literal(st, a), literal(st, b)) {
                (Some(k), _) => (k, b, ["Lin.mul_pos", "Lin.mul_neg"]),
                (None, Some(k)) => (k, a, ["Lin.mul_pos_r", "Lin.mul_neg_r"]),
                (None, None) => return,
            };
            let (pt, nt) = int_parts(st, t);
            for (part, of, lemma) in [(px, pt, lp), (nx, nt, ln)] {
                let product = tm!(st, ["Nat.mul" k of]);
                let lemma = konst(st, lemma);
                let h = tm!(st, [lemma k t]);
                eq_facts(st, part, product, h, out);
            }
        }
        // Rounding toward zero divides the two parts: each is a quotient or
        // remainder on `Nat`, which has its own facts ([`quotient_facts`]).
        (op @ ("Int.tdiv" | "Int.tmod"), &[a, m]) => {
            let Some(m) = literal(st, m).filter(|m| numeral(st, *m) > Some(Z::zero())) else {
                return;
            };
            let (op, lemmas) = match op {
                "Int.tdiv" => ("Nat.div", ["Lin.tdiv_pos", "Lin.tdiv_neg"]),
                _ => ("Nat.mod", ["Lin.tmod_pos", "Lin.tmod_neg"]),
            };
            let (pa, na) = int_parts(st, a);
            for ((part, of), lemma) in [(px, pa), (nx, na)].into_iter().zip(lemmas) {
                let (op, lemma) = (konst(st, op), konst(st, lemma));
                let value = tm!(st, [op of m]);
                let h = tm!(st, [lemma m a]);
                eq_facts(st, part, value, h, out);
            }
        }
        ("Int.subNatNat", &[m, n]) => {
            let (left, right) = (add(st, px, n), add(st, m, nx));
            let h = tm!(st, ["Lin.subNatNat_pn" m n]);
            eq_facts(st, left, right, h, out);
        }
        ("PSigma.fst", &[ty, fam, r]) if is_int(st, ty) => {
            let Some(bound) = signed_range_bound(st, fam) else {
                return;
            };
            let snd = second(st, x, [ty, fam, r]);
            let h = tm!(st, ["Lin.mag_pos" x bound snd]);
            out.push(Fact::Le(px, bound, h));
            let h = tm!(st, ["Lin.mag_neg" x bound snd]);
            out.push(Fact::Le(nx, succ(st, bound), h));
        }
        _ => {}
    }
}

/// The natural that the `Int` numeral `t` is, where it is not negative.
fn literal(st: &Store, t: Tm) -> Option<Tm> {
    match spine(st, int_value(st, t)) {
        Some(("Int.ofNat", args)) if args.len() == 1 && numeral(st, args[0]).is_some() => {
            Some(args[0])
        }
        _ => None,
    }
}

/// `fun n => n`.
fn is_identity(st: &Store, t: Tm) -> bool {
    matches!(st.tm_view(t), View::Lam { body, .. } if is_bound_0(st, body))
}

/// The width of the prelude's range `name`, `uW.fits` or `iW.fits`.
fn fits_width(name: &str, signed: bool) -> Option<u32> {
    [8u32, 16, 32, 64, 128]
        .into_iter()
        .find(|w| name == c::kernel::fits_name(*w, signed))
}

fn is_literal(st: &Store, t: Tm) -> bool {
    matches!(st.tm_view(t), View::Nat { .. })
}

/// The bound `max` of an unsigned snapshot's range: the prelude's
/// `uW.fits` (`c::kernel::fits_name`), `max = 2^W - 1`, or the range
/// written out, `fun v => v <= max`.
fn unsigned_range_bound(st: &mut Store, fam: Tm) -> Option<Tm> {
    match st.tm_view(fam) {
        View::Const { name, .. } => {
            let w = fits_width(st.name(name), false)?;
            Some(num(st, u128::MAX >> (128 - w)))
        }
        View::Lam { body, .. } => match spine(st, body) {
            Some(("Nat.le", args)) => match args[..] {
                [v, bound] if is_bound_0(st, v) && is_literal(st, bound) => Some(bound),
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
fn signed_range_bound(st: &mut Store, fam: Tm) -> Option<Tm> {
    match st.tm_view(fam) {
        View::Const { name, .. } => {
            let w = fits_width(st.name(name), true)?;
            Some(num(st, u128::MAX >> (129 - w)))
        }
        View::Lam { body, .. } => {
            let (_, le_args) = spine(st, body).filter(|(h, _)| *h == "Nat.le")?;
            let [mag, bound] = le_args[..] else {
                return None;
            };
            let (_, rec_args) = spine(st, mag).filter(|(h, _)| *h == "Int.rec")?;
            match rec_args[..] {
                [_, on, neg, v]
                    if is_literal(st, bound)
                        && is_bound_0(st, v)
                        && is_identity(st, on)
                        && is_identity(st, neg) =>
                {
                    Some(bound)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Calls `f` on each application in the applications `t` is made of, once,
/// the first time it is met from left to right, before its parts.
fn applications(st: &Store, t: Tm, seen: &mut FxMap<Tm, ()>, f: &mut dyn FnMut(Tm)) {
    let View::App { f: g, a } = st.tm_view(t) else {
        return;
    };
    if seen.insert(t, ()).is_some() {
        return;
    }
    f(t);
    applications(st, g, seen, f);
    applications(st, a, seen, f);
}

/// The operands of each `Nat.sub a b` in the terms of the facts.
fn subtractions(st: &Store, facts: &[Fact]) -> Vec<(Tm, Tm)> {
    let (mut seen, mut out) = (FxMap::default(), vec![]);
    for f in facts {
        let Fact::Le(s, t, _) = *f else { continue };
        for t in [s, t] {
            applications(st, t, &mut seen, &mut |t| {
                if let Some(("Nat.sub", args)) = spine(st, t)
                    && let [a, b] = args[..]
                {
                    out.push((a, b));
                }
            });
        }
    }
    out
}

/// `False` from the facts, splitting on `Nat` subtractions and on the `!=`
/// facts it takes (at most `SPLITS` deep).
fn cases(
    st: &mut Store,
    facts: Vec<Fact>,
    splits: usize,
    fresh: &mut usize,
    store: Option<&Plans>,
    compact: bool,
) -> Result<Tm, GaveUp> {
    let zero = num(st, 0);
    // A subtraction whose cases are already facts is not split again.
    let open = subtractions(st, &facts).into_iter().find_map(|(a, b)| {
        let diff = tm!(st, ["Nat.sub" a b]);
        let sum = add(st, diff, b);
        (!facts.iter().any(|f| {
            matches!(f, Fact::Le(s, t, _)
                if (*s, *t) == (sum, a) || (*s, *t) == (diff, zero))
        }))
        .then_some((a, b, diff, sum))
    });
    let Some((a, b, diff, sum)) = open else {
        // Most proofs need no `!=` fact, and each split doubles the work.
        let stopped = match Case::prepare(st, &facts, store) {
            Ok(case) => return case.proof(st, fresh, compact),
            Err(stopped) => stopped,
        };
        let Some((s, t, h)) = next_ne(st, &facts) else {
            return Err(stopped);
        };
        if splits >= SPLITS {
            return Err(GaveUp::Cap("splits", SPLITS));
        }
        // Another `!=` of the same two terms says no more.
        let mut rest = facts;
        rest.retain(
            |f| !matches!(f, Fact::Ne(a, b, _) if (*a, *b) == (s, t) || (*a, *b) == (t, s)),
        );
        let mut branch = |st: &mut Store, s: Tm, t: Tm| -> Result<Tm, GaveUp> {
            let below = succ(st, s);
            *fresh += 1;
            let x = format!("$lin.h{fresh}");
            let mut fs = rest.clone();
            fs.push(Fact::Le(below, t, mk::var(st, &x)));
            let body = cases(st, fs, splits + 1, fresh, store, compact)?;
            let domain = le(st, below, t);
            lam(st, domain, &x, body)
        };
        let k1 = branch(st, s, t)?;
        let k2 = branch(st, t, s)?;
        return Ok(tm!(st, ["Lin.split_ne" s t h k1 k2]));
    };
    if splits >= SPLITS {
        return Err(GaveUp::Cap("splits", SPLITS));
    }
    *fresh += 1;
    let (h1, e1) = (format!("$lin.h{fresh}"), format!("$lin.e{fresh}"));
    let (h, e) = (mk::var(st, &h1), mk::var(st, &e1));
    let mut fs = facts.clone();
    fs.push(Fact::Le(b, a, h));
    eq_facts(st, sum, a, e, &mut fs);
    let body = cases(st, fs, splits + 1, fresh, store, compact)?;
    let (above, equal) = (le(st, b, a), tm!(st, ["Eq" @[1] ["Nat"] sum a]));
    let body = lam(st, equal, &e1, body)?;
    let k1 = lam(st, above, &h1, body)?;
    *fresh += 1;
    let (h2, e2) = (format!("$lin.h{fresh}"), format!("$lin.e{fresh}"));
    let (h, e) = (mk::var(st, &h2), mk::var(st, &e2));
    let below = succ(st, a);
    let mut fs = facts;
    fs.push(Fact::Le(below, b, h));
    let at_most = tm!(st, ["Nat.le_of_eq'" diff zero e]);
    fs.push(Fact::Le(diff, zero, at_most));
    let body = cases(st, fs, splits + 1, fresh, store, compact)?;
    let (below, equal) = (le(st, below, b), tm!(st, ["Eq" @[1] ["Nat"] diff zero]));
    let body = lam(st, equal, &e2, body)?;
    let k2 = lam(st, below, &h2, body)?;
    Ok(tm!(st, ["Lin.split_sub" a b k1 k2]))
}

/// The `!=` fact to split on: the first that another fact leaves one side
/// of, as `a <= b` does of `a != b`, else the first.
fn next_ne(st: &mut Store, facts: &[Fact]) -> Option<(Tm, Tm, Tm)> {
    let unequal: Vec<_> = facts
        .iter()
        .filter_map(|f| match *f {
            Fact::Ne(s, t, h) => Some((s, t, h)),
            Fact::Le(..) => None,
        })
        .collect();
    let &first = unequal.first()?;
    if unequal.len() == 1 {
        return Some(first);
    }
    Some(one_sided(st, facts, &unequal).unwrap_or(first))
}

/// The first of the `unequal` terms that a fact orders. None also where the
/// facts pass a limit.
fn one_sided(st: &mut Store, facts: &[Fact], unequal: &[(Tm, Tm, Tm)]) -> Option<(Tm, Tm, Tm)> {
    let mut atoms = Atoms::default();
    let mut read = |a: Tm, b: Tm| Some((atoms.read(st, a).ok()?, atoms.read(st, b).ok()?));
    let mut ordered = vec![];
    for f in facts {
        if let Fact::Le(s, t, _) = *f {
            ordered.push(read(s, t)?);
        }
    }
    let unequal: Vec<_> = unequal
        .iter()
        .map(|&ne| Some((ne, read(ne.0, ne.1)?)))
        .collect::<Option<_>>()?;
    let forms = atoms.forms();
    let mut rows = Derivation::default();
    let mut row = |a: ExprId, b: ExprId| {
        let row = rows.input(forms[a].as_ref()?, forms[b].as_ref()?);
        Some(rows.tighten(row))
    };
    // the strongest bound on each sum of atoms
    let mut bounds: BTreeMap<Vec<Z>, Z> = BTreeMap::new();
    for (a, b) in ordered {
        let Row { e, r, .. } = row(a, b)?;
        let bound = bounds.entry(e).or_insert_with(|| r.clone());
        if r < *bound {
            *bound = r;
        }
    }
    unequal.into_iter().find_map(|(ne, (a, b))| {
        let implied = |Row { e, r, .. }: Row| {
            // an atom is at least 0
            let natural = !r.is_negative() && e.iter().all(|v| !v.is_positive());
            natural || bounds.get(&e).is_some_and(|bound| *bound <= r)
        };
        (implied(row(a, b)?) || implied(row(b, a)?)).then_some(ne)
    })
}

/// `fun (x : domain) => body`, `body` naming `x`.
fn lam(st: &mut Store, domain: Tm, x: &str, body: Tm) -> Result<Tm, GaveUp> {
    let body = bind_var(st, body, x).ok_or(GaveUp::NotImplied)?;
    Ok(mk::lam(st, domain, body))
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
    fn prepare(st: &mut Store, facts: &[Fact], store: Option<&Plans>) -> Result<Self, GaveUp> {
        let mut atoms = Atoms::default();
        let mut inputs = vec![];
        for fact in facts {
            if let Fact::Le(lhs, rhs, proof) = *fact {
                inputs.push(Input {
                    left: atoms.read(st, lhs)?,
                    right: atoms.read(st, rhs)?,
                    lhs,
                    rhs,
                    proof,
                });
            }
        }
        let n = atoms.terms.len();
        let zero = num(st, 0);
        let left = atoms.read(st, zero)?;
        for i in 0..n {
            let a = atoms.terms[i];
            inputs.push(Input {
                left,
                right: atoms.read(st, a)?,
                lhs: zero,
                rhs: a,
                proof: tm!(st, ["Nat.zero_le'" a]),
            });
        }
        let forms = atoms.forms();
        let mut plan = Derivation::default();
        let mut rows = Vec::with_capacity(inputs.len());
        for input in &inputs {
            let (Some(l), Some(r)) = (&forms[input.left], &forms[input.right]) else {
                return Err(GaveUp::Cap("coefficients", 127));
            };
            rows.push(plan.input(l, r));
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

    fn proof(&self, st: &mut Store, fresh: &mut usize, compact: bool) -> Result<Tm, GaveUp> {
        *fresh += 1;
        let env_name = format!("$lin.env{fresh}");
        let prefix = format!("$lin.{fresh}.");
        let env = mk::var(st, &env_name);
        for (i, _) in self.plan.weights(&self.last).unwrap_or_default() {
            let f = &self.inputs[i];
            trial::keep_fact(f.proof, le(st, f.lhs, f.rhs));
        }
        let certificate = if compact && trial::certificates() {
            self.certificate(st, env)
        } else {
            None
        };
        if let Some(body) = certificate {
            trial::note("cert");
            return self.closed(st, body, &env_name);
        }
        trial::note(if self.plan.weights(&self.last).is_some() { "sum" } else { "cut" });
        let mut p = Proof::new(st, env, &self.atoms, &prefix);
        let body = if compact && let Some(terms) = self.plan.weights(&self.last) {
            let sum = p.balanced(st, &self.inputs, &terms);
            p.farkas(st, sum)
        } else {
            p.canonical_proof(st, &self.inputs, &self.plan, &self.last)
                .ok_or(GaveUp::NotImplied)?
        };
        self.closed(st, body, &env_name)
    }

    /// `body` with the environment named `env_name` and each atom written
    /// once.
    fn closed(&self, st: &mut Store, body: Tm, env_name: &str) -> Result<Tm, GaveUp> {
        let entries: Vec<(usize, Tm)> = self.atoms.terms.iter().copied().enumerate().collect();
        let zero = num(st, 0);
        let value = table(st, &entries, zero);
        let ty = tm!(st, [pi["Nat"]["Nat"]]);
        let body = bind_var(st, body, env_name).ok_or(GaveUp::NotImplied)?;
        let body = mk::let_e(st, ty, value, body);
        share::share(st, body, &self.atoms).ok_or(GaveUp::NotImplied)
    }

    /// The refutation as data that `Cert.check` accepts, or none where it
    /// rounds. The zero bounds of the atoms are what is left over.
    fn certificate(&self, st: &mut Store, env: Tm) -> Option<Tm> {
        let weights = self.plan.weights(&self.last)?;
        let forms = self.atoms.forms();
        // the inputs end with the zero bounds, one per atom
        let bounds = self.inputs.len() - self.atoms.terms.len();
        let mut exprs: Vec<Option<Tm>> = vec![None; self.atoms.exprs.len()];
        let slack = -&self.last.r - Z::one();
        // Every sum of coefficients and constants is below this.
        let mut most: Z = &slack + 2;
        let mut rest = num(st, slack);
        rest = tm!(st, ["Cert.E.lit" rest]);
        // a sum that says `e * x + s < 0` refutes itself
        for (i, w) in self.last.e.iter().enumerate().filter(|(_, w)| !w.is_zero()) {
            let (k, atom) = (num(st, w.clone()), num(st, i));
            most += w;
            rest = tm!(st, ["Cert.E.add" ["Cert.E.mul" k ["Cert.E.atom" atom]] rest]);
        }
        let mut facts = vec![];
        for (i, w) in &weights {
            let k = num(st, w.clone());
            if let Some(atom) = i.checked_sub(bounds) {
                let atom = num(st, atom);
                most += w;
                rest = tm!(st, ["Cert.E.add" ["Cert.E.mul" k ["Cert.E.atom" atom]] rest]);
                continue;
            }
            let input = &self.inputs[*i];
            for side in [input.left, input.right] {
                let (coefs, constant) = forms[side].as_ref()?;
                most += w * (coefs.iter().sum::<Z>() + constant);
            }
            let l = self.atoms.data(st, input.left, &mut exprs);
            let r = self.atoms.data(st, input.right, &mut exprs);
            facts.push((k, l, r, input.proof));
        }
        let mut cert = tm!(st, ["Cert.rest" rest]);
        for &(k, l, r, _) in facts.iter().rev() {
            cert = tm!(st, ["Cert.use" k l r cert]);
        }
        let base = num(st, Z::one() << most.bits().next_multiple_of(64));
        if std::env::var_os("LIN_WHY").is_some() {
            for (i, a) in self.atoms.terms.iter().enumerate() {
                eprintln!("ATOM {i} {}", trial::show(st, *a, 4));
            }
            for ((k, l, r, _), (i, _)) in facts.iter().zip(weights.iter().filter(|(i, _)| *i < bounds)) {
                let f = &self.inputs[*i];
                eprintln!("FACT {} * {} <= {}   FROM {} <= {}", trial::show(st, *k, 9), trial::show(st, *l, 9), trial::show(st, *r, 9),
                    trial::show(st, f.lhs, 9), trial::show(st, f.rhs, 9));
            }
            eprintln!("REST {} BASE {}", trial::show(st, rest, 40), trial::show(st, base, 1));
        }
        trial::keep(base, cert);
        let mut proof = tm!(st, ["Cert.cert" env base cert ["Eq.refl" @[1] ["Bool"] ["Bool.true"]]]);
        for (.., h) in facts {
            proof = mk::app(st, proof, h);
        }
        Some(proof)
    }
}

/// The value of each power of two `pow2(e)` (the prelude's, which Core
/// states shifts with) at a numeral `e` that the facts mention, as two
/// facts: `pow2(8) = 256` is `pow2(8) <= 256` and `256 <= pow2(8)`, each by
/// `Nat.le.refl 256`, which the kernel converts by computing the power
/// (`logic.hole.linear.facts`). The power stays an atom; no other call is
/// computed.
fn powers(st: &mut Store, facts: &[Fact]) -> Vec<Fact> {
    let mut found: Vec<(Tm, Z)> = vec![];
    let mut seen: FxMap<Tm, ()> = FxMap::default();
    for f in facts {
        let (Fact::Le(s, t, _) | Fact::Ne(s, t, _)) = f;
        for t in [s, t] {
            // the last argument first
            let mut stack = vec![*t];
            while let Some(t) = stack.pop() {
                let View::App { f, a } = st.tm_view(t) else {
                    continue;
                };
                if seen.insert(t, ()).is_some() {
                    continue;
                }
                if mk::as_const(st, f) == Some("pow2")
                    && let Some(value) = power_of_two(st, a)
                {
                    found.push((t, value));
                }
                stack.extend([f, a]);
            }
        }
    }
    let mut out = vec![];
    for (t, v) in found {
        let v = num(st, v);
        let refl = tm!(st, ["Nat.le.refl" v]);
        out.extend([Fact::Le(t, v, refl), Fact::Le(v, t, refl)]);
    }
    out
}

/// A proof of `goal` by `linear`, or why not. Goals: `a <= b` (so also
/// `a < b`), `a = b` and `!(a = b)` on `Nat`, the same and `a < b` on
/// `Int`, and `False`.
pub(super) fn prove(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Result<Tm, GaveUp> {
    prove_id(k, st, l, goal, None)
}

/// [`prove`], reusing the cancellation plans of `plans`.
pub(super) fn prove_id(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    plans: Option<&Plans>,
) -> Result<Tm, GaveUp> {
    let mut scope = Scope::new(k, l);
    let goal = scope.normal(st, goal);
    match scope.prove(st, goal, plans) {
        // The facts that name what the goal names come first, and most
        // proofs need no more. Every further fact has a cost, and could
        // pass a limit that they stay under.
        Err(_) if scope.follow(st) => scope.prove(st, goal, plans),
        found => found,
    }
}

/// Trial only: a switch for certificates, and one line per proof on stderr.
mod trial {
    use super::*;
    use std::cell::RefCell;
    use std::sync::LazyLock;
    use std::time::Duration;

    static CERT: LazyLock<bool> = LazyLock::new(|| std::env::var_os("LIN_CERT").is_some());
    static TIME: LazyLock<Option<String>> = LazyLock::new(|| std::env::var("LIN_TIME").ok());
    thread_local!(static CASES: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) });

    pub(super) fn certificates() -> bool {
        *CERT
    }

    pub(super) fn note(case: &'static str) {
        if TIME.is_some() {
            CASES.with_borrow_mut(|c| c.push(case));
        }
    }

    thread_local!(static PARTS: RefCell<Vec<(Tm, Tm)>> = const { RefCell::new(vec![]) });

    thread_local!(static FACTS: RefCell<Vec<(Tm, Tm)>> = const { RefCell::new(vec![]) });

    pub(super) fn keep_fact(proof: Tm, says: Tm) {
        FACTS.with_borrow_mut(|c| c.push((proof, says)));
    }

    /// The time to type what each fact used says, and its proof: what any
    /// encoding pays.
    pub(super) fn facts(k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[(String, c::LogicalTy)], goal: &c::LogicalTy) {
        let facts = FACTS.with_borrow_mut(std::mem::take);
        if !TIME.as_ref().is_some_and(|t| t == "facts") {
            return;
        }
        let t = std::time::Instant::now();
        let mut open = 0;
        for (proof, says) in &facts {
            let says = c::LogicalTy::Ty { r#type: *says };
            if matches!(st.tm_view(*proof), View::Var { .. }) || !k.has_type(st, l, proof, &says) {
                // the negated goal, or a fact of a split
                open += 1;
                let refl = {
                    let z = num(st, 0);
                    tm!(st, ["Nat.zero_le'" z])
                };
                k.has_type(st, l, &refl, &says);
            }
        }
        if let Some(f) = facts.first() {
            k.has_type(st, l, &f.0, goal);
        }
        eprintln!("FACTS {} open {open} {:?}", facts.len(), t.elapsed());
    }

    pub(super) fn keep(base: Tm, cert: Tm) {
        PARTS.with_borrow_mut(|c| c.push((base, cert)));
    }

    /// The time to compute `Cert.check` alone, and at each half of it.
    pub(super) fn parts(k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[(String, c::LogicalTy)]) {
        let parts = PARTS.with_borrow_mut(std::mem::take);
        if !TIME.as_ref().is_some_and(|t| t == "parts") {
            return;
        }
        for (base, cert) in parts {
            let yes = tm!(st, ["Bool.true"]);
            let refl = tm!(st, ["Eq.refl" @[1] ["Bool"] yes]);
            let ty = tm!(st, ["Eq" @[1] ["Bool"] ["Cert.check" base cert] yes]);
            let t = std::time::Instant::now();
            let nat = c::LogicalTy::Ty { r#type: konst(st, "Nat") };
            assert!(k.has_type(st, l, &base, &nat));
            let none = t.elapsed();
            let cty = c::LogicalTy::Ty { r#type: konst(st, "Cert") };
            let t = std::time::Instant::now();
            assert!(k.has_type(st, l, &cert, &cty));
            let typed = t.elapsed();
            let t = std::time::Instant::now();
            assert!(k.has_type(st, l, &refl, &c::LogicalTy::Ty { r#type: ty }));
            eprintln!("PART scope {:?} typed {:?} check {:?}", none, typed, t.elapsed());
        }
    }

    pub(super) fn start() {
        PARTS.with_borrow_mut(Vec::clear);
        FACTS.with_borrow_mut(Vec::clear);
        CASES.with_borrow_mut(Vec::clear);
    }

    pub(super) fn report(st: &Store, proof: Tm, build: Duration, check: Duration, encoding: Encoding, ok: bool) {
        let Some(mode) = &*TIME else { return };
        let cases = CASES.with_borrow(|c| c.join("+"));
        let (mut seen, mut tree) = (FxMap::default(), 0);
        if mode == "size" {
            tree = size(st, proof, &mut seen);
        }
        eprintln!(
            "LIN {} {ok} {:.1} {:.1} {} {tree} {}",
            encoding as u8,
            build.as_secs_f64() * 1e6,
            check.as_secs_f64() * 1e6,
            seen.len(),
            if cases.is_empty() { "path" } else { &cases },
        );
    }

    pub(super) fn show(st: &Store, t: Tm, depth: u32) -> String {
        if depth == 0 {
            return "..".into();
        }
        if let Some((h, args)) = spine(st, t) {
            let args: Vec<_> = args.iter().map(|a| show(st, *a, depth - 1)).collect();
            return format!("({h} {})", args.join(" "));
        }
        match st.tm_view(t) {
            View::App { f, a } => format!("({} {})", show(st, f, depth - 1), show(st, a, depth - 1)),
            View::Nat { n } => st.name(n).to_string(),
            View::Var { x } => st.name(x).to_string(),
            _ => "?".into(),
        }
    }

    fn size(st: &Store, t: Tm, seen: &mut FxMap<Tm, u64>) -> u64 {
        if let Some(n) = seen.get(&t) {
            return *n;
        }
        let parts = match st.tm_view(t) {
            View::App { f, a } => vec![f, a],
            View::Lam { body, domain, .. } => vec![domain, body],
            View::Pi { domain, body } => vec![domain, body],
            View::LetE { ty, value, body, .. } => vec![ty, value, body],
            _ => vec![],
        };
        let n = 1 + parts.into_iter().map(|p| size(st, p, seen)).sum::<u64>();
        seen.insert(t, n);
        n
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Encoding {
    /// A chain of comparisons where one suffices, else as `Compact`.
    Direct,
    Compact,
    Canonical,
}

impl Scope<'_, '_> {
    /// A proof of `goal`, as [`Self::normal`] reads it.
    fn prove(&mut self, st: &mut Store, goal: Tm, plans: Option<&Plans>) -> Result<Tm, GaveUp> {
        let a = c::LogicalTy::Ty { r#type: goal };
        // A kernel rejection can fall back to the previous encoding. A
        // numeric search failure, including any cap, always returns at once.
        let mut refused = None;
        for encoding in [Encoding::Direct, Encoding::Compact, Encoding::Canonical] {
            let plans = plans.filter(|_| encoding != Encoding::Canonical);
            trial::start();
            let t0 = std::time::Instant::now();
            let proof = self.build(st, goal, plans, encoding)?;
            let t1 = std::time::Instant::now();
            trial::parts(&self.k, st, self.l);
            trial::facts(&self.k, st, self.l, &a);
            let t1b = std::time::Instant::now();
            let ok = refused != Some(proof) && self.k.has_type(st, self.l, &proof, &a);
            trial::report(st, proof, t1 - t0, t1b.elapsed(), encoding, ok);
            if !ok && std::env::var_os("LIN_WHY").is_some() {
                eprintln!("WHY {:?}", self.k.check(st, self.l, &proof, &a).err());
            }
            if ok {
                return Ok(proof);
            }
            refused = Some(proof);
        }
        Err(GaveUp::NotImplied)
    }

    /// `False` from the facts reached from `start`.
    fn refute(
        &mut self,
        st: &mut Store,
        start: Vec<Fact>,
        fresh: &mut usize,
        plans: Option<&Plans>,
        encoding: Encoding,
    ) -> Result<Tm, GaveUp> {
        let facts = self.facts_for(st, start)?;
        cases(st, facts, 0, fresh, plans, encoding != Encoding::Canonical)
    }

    fn build(
        &mut self,
        st: &mut Store,
        goal: Tm,
        plans: Option<&Plans>,
        encoding: Encoding,
    ) -> Result<Tm, GaveUp> {
        let fresh = &mut 0;
        // `@false`, `false === true`: as `False`.
        if goal == tm!(st, ["Eq" @[1] ["Bool"] ["Bool.false"] ["Bool.true"]]) {
            let absurd = self.refute(st, vec![], fresh, plans, encoding)?;
            return Ok(tm!(st, ["False.elim" @[0] goal absurd]));
        }
        if let Some(domain) = term::negation(st, goal) {
            match spine(st, domain) {
                Some(("Eq", args))
                    if args.len() == 3 && (is_nat(st, args[0]) || is_int(st, args[0])) => {}
                _ => return Err(GaveUp::NotImplied),
            }
            let h = mk::var(st, NEGATED);
            let start = comparisons(st, h, domain);
            let body = self.refute(st, start, fresh, plans, encoding)?;
            return lam(st, domain, NEGATED, body);
        }
        let Some((head, args)) = spine(st, goal) else {
            return Err(GaveUp::NotImplied);
        };
        // `x <= y`, refuting `y < x`.
        let mut at_most = |st: &mut Store, x: Tm, y: Tm| {
            let start = vec![negated(st, x, y)];
            let body = self.refute(st, start, fresh, plans, encoding)?;
            not_above(st, x, y, body)
        };
        match (head, args.as_slice()) {
            ("False", _) if args.is_empty() => self.refute(st, vec![], fresh, plans, encoding),
            ("Nat.le", &[x, y]) => {
                let start = vec![negated(st, x, y)];
                let facts = self.facts_for(st, start)?;
                let body = if encoding == Encoding::Direct && direct::unsplit(st, &facts) {
                    // First comes the negated goal. The zero bounds are
                    // appended in prepare. Neither may be a path premise.
                    let end = facts.len();
                    let case = Case::prepare(st, &facts, plans)?;
                    if let Some(path) = direct::path(st, &case.inputs[1..end], x, y) {
                        return Ok(path);
                    }
                    case.proof(st, fresh, true)?
                } else {
                    cases(st, facts, 0, fresh, plans, encoding != Encoding::Canonical)?
                };
                not_above(st, x, y, body)
            }
            ("Eq", &[ty, x, y]) if is_nat(st, ty) => {
                let p = at_most(st, x, y)?;
                let q = at_most(st, y, x)?;
                Ok(tm!(st, ["Nat.le_antisymm'" x y p q]))
            }
            // On `Int`, the same goal over the parts (`Lin.pn_le` and the
            // rest).
            ("Int.le", &[x, y]) => {
                let (l, r) = int_sides(st, x, y);
                let p = at_most(st, l, r)?;
                Ok(tm!(st, ["Lin.pn_le" x y p]))
            }
            ("Int.lt", &[x, y]) => {
                let (l, r) = int_sides(st, x, y);
                let l = succ(st, l);
                let p = at_most(st, l, r)?;
                Ok(tm!(st, ["Lin.pn_lt" x y p]))
            }
            ("Eq", &[ty, x, y]) if is_int(st, ty) => {
                let (l, r) = int_sides(st, x, y);
                let p = at_most(st, l, r)?;
                let q = at_most(st, r, l)?;
                let e = tm!(st, ["Nat.le_antisymm'" l r p q]);
                Ok(tm!(st, ["Lin.pn_eq" x y e]))
            }
            _ => Err(GaveUp::NotImplied),
        }
    }
}

/// The name of the negated goal while it is refuted.
const NEGATED: &str = "$lin.goal";

/// `y < x`, assumed.
fn negated(st: &mut Store, x: Tm, y: Tm) -> Fact {
    let above = succ(st, y);
    Fact::Le(above, x, mk::var(st, NEGATED))
}

/// `x <= y` by `Nat.le_of_not_lt`, `body` refuting [`negated`].
fn not_above(st: &mut Store, x: Tm, y: Tm, body: Tm) -> Result<Tm, GaveUp> {
    let above = succ(st, y);
    let domain = le(st, above, x);
    let not = lam(st, domain, NEGATED, body)?;
    Ok(tm!(st, ["Nat.le_of_not_lt" x y not]))
}

/// The tests' formulas, written as trees.
#[cfg(test)]
mod written {
    use super::*;
    pub(super) use c::tree::{app, apps, bound, id, lam, nat, var};

    pub(super) fn konst(name: &str) -> c::TmTree {
        c::tree::c(name, &[])
    }

    pub(super) fn nat_ty() -> c::TmTree {
        konst("Nat")
    }

    pub(super) fn le(a: c::TmTree, b: c::TmTree) -> c::TmTree {
        apps(konst("Nat.le"), [a, b])
    }

    pub(super) fn succ(a: c::TmTree) -> c::TmTree {
        apps(konst("Nat.succ"), [a])
    }

    pub(super) fn twice(a: c::TmTree) -> c::TmTree {
        apps(konst("Nat.mul"), [nat(2), a])
    }

    pub(super) fn add(a: c::TmTree, b: c::TmTree) -> c::TmTree {
        apps(konst("Nat.add"), [a, b])
    }

    pub(super) fn fact(st: &mut Store, s: &c::TmTree, t: &c::TmTree, h: &str) -> Fact {
        Fact::Le(id(st, s), id(st, t), mk::var(st, h))
    }

    /// The proof of `False` from facts that need no split.
    pub(super) fn one_case(
        st: &mut Store,
        facts: &[Fact],
        plans: Option<&Plans>,
        compact: bool,
    ) -> Tm {
        let case = Case::prepare(st, facts, plans).unwrap();
        case.proof(st, &mut 0, compact).unwrap()
    }

    /// Whether the constant or variable `name` occurs in `t`.
    pub(super) fn names(st: &Store, t: Tm, name: &str) -> bool {
        term::any(st, t, &mut |u| {
            mk::as_const(st, u) == Some(name) || mk::as_var(st, u) == Some(name)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::trees::prop;
    use super::written::*;
    use super::{Atoms, Fact, Proof, Scope, c, mk, subtractions};

    #[test]
    fn only_reachable_rows_take_indices() {
        let let_e = |ty, value, body| c::TmTree::LetE {
            ty: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        };
        let st = &mut c::new_store();
        let (env, atoms) = (mk::var(st, "env"), Atoms::default());
        let mut p = Proof::new(st, env, &atoms, "$lin.1.");
        let row = |i| var(&format!("$lin.1.r{i}"));
        // The dead row also references a dead predecessor. The last
        // row needs one predecessor in its type and one in its value.
        p.rows = [
            (nat_ty(), nat(1)),
            (nat_ty(), nat(2)),
            (nat_ty(), row(1)),
            (nat_ty(), row(0)),
            (row(3), lam(nat_ty(), row(0))),
        ]
        .map(|(ty, value)| (id(st, &ty), id(st, &value)))
        .to_vec();
        let expected = let_e(
            nat_ty(),
            nat(1),
            let_e(
                nat_ty(),
                bound(0),
                let_e(bound(0), lam(nat_ty(), bound(2)), bound(0)),
            ),
        );
        let (last, expected) = (id(st, &row(4)), id(st, &expected));
        assert_eq!(p.close(st, last), Some(expected));
    }

    #[test]
    fn equations_solved_one_after_another_do_not_use_up_the_rows() {
        // `x1 = x0 + 1, .., x15 = x14 + 1`, as straight-line code leaves
        // them, and 15 facts that name every `x`. Each equation solved
        // replaces an unknown in all of those: more than `ROWS` steps, with
        // no more than 45 rows at any time.
        let st = &mut c::new_store();
        let xs: Vec<_> = (0..16).map(|i| var(&format!("x{i}"))).collect();
        let mut facts = vec![];
        for (i, pair) in xs.windows(2).enumerate() {
            let next = add(pair[0].clone(), nat(1));
            facts.push(fact(st, &pair[1], &next, &format!("up{i}")));
            facts.push(fact(st, &next, &pair[1], &format!("down{i}")));
        }
        for k in 1..=15 {
            let all = (xs.iter().cloned()).fold(apps(konst("Nat.mul"), [nat(k), var("x0")]), add);
            // at least 120, the sum of `0..16`
            facts.push(fact(
                st,
                &all,
                &nat(if k == 15 { 119 } else { 1000 }),
                &format!("sum{k}"),
            ));
        }
        for compact in [true, false] {
            let proof = one_case(st, &facts, None, compact);
            assert!(names(st, proof, "sum15"));
        }
    }

    #[test]
    fn both_encodings_check_and_the_compact_one_needs_its_actual_premises() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        // 2*x + y <= 5 and 3 <= x. The second fact must be scaled by two.
        let left = add(twice(var("x")), var("y"));
        let mut locals = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
            ("a".into(), prop(st, &le(left.clone(), nat(5)))),
            ("b".into(), prop(st, &le(nat(3), var("x")))),
        ];
        let facts = [
            fact(st, &left, &nat(5), "a"),
            fact(st, &nat(3), &var("x"), "b"),
        ];
        let goal = prop(st, &konst("False"));
        let compact = one_case(st, &facts, None, true);
        let canonical = one_case(st, &facts, None, false);
        assert!(names(st, compact, "Lin.scale_le"));
        assert!(!names(st, compact, "Lin.restate"));
        assert!(names(st, canonical, "Lin.restate"));
        for proof in [&compact, &canonical] {
            assert!(k.has_type(st, &locals, proof, &goal));
        }
        locals[3].1 = prop(st, &le(nat(2), var("x")));
        assert!(!k.has_type(st, &locals, &compact, &goal));
    }

    #[test]
    fn parity_contradiction_keeps_the_checked_rounding_steps() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let twice = twice(var("x"));
        let locals = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("a".into(), prop(st, &le(twice.clone(), nat(5)))),
            ("b".into(), prop(st, &le(nat(5), twice.clone()))),
        ];
        let facts = [
            fact(st, &twice, &nat(5), "a"),
            fact(st, &nat(5), &twice, "b"),
        ];
        let proof = one_case(st, &facts, None, true);
        assert_eq!(proof, one_case(st, &facts, None, false));
        assert!(names(st, proof, "Lin.tighten"));
        let goal = prop(st, &konst("False"));
        assert!(k.has_type(st, &locals, &proof, &goal));
    }

    /// A term that uses each of its 200 levels twice has 400 nodes and
    /// `2^200` paths, so this ends only if every walk goes into a node once.
    #[test]
    fn terms_that_share_their_parts_are_walked_once() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (n, f) = (mk::c(st, "Nat", &[]), mk::var(st, "f"));
        let (x, y) = (mk::var(st, "x"), mk::var(st, "y"));
        let (mut opaque, mut sum) = (x, y);
        for _ in 0..200 {
            opaque = mk::apps(st, f, [opaque, opaque]);
            sum = super::add(st, sum, sum);
        }
        let to = mk::pi(st, n, n);
        let to = mk::pi(st, n, to);
        let ty = |t| c::LogicalTy::Ty { r#type: t };
        let absurd = ty(id(st, &konst("False")));
        // f .. < x is given, and x + (y + ..) < f .. assumed
        let given = super::succ(st, opaque);
        let given = Fact::Le(given, x, mk::var(st, "h"));
        let above = super::add(st, x, sum);
        let assumed = super::negated(st, opaque, above);
        let mut l = vec![
            ("x".into(), ty(n)),
            ("y".into(), ty(n)),
            ("f".into(), ty(to)),
        ];
        for (x, fact) in [("h", given), (super::NEGATED, assumed)] {
            let Fact::Le(s, t, _) = fact else {
                unreachable!()
            };
            l.push((x.into(), ty(super::le(st, s, t))));
        }
        let mut scope = Scope::new(&k, &l);
        let facts = scope.facts_for(st, vec![assumed]).unwrap();
        assert!(subtractions(st, &facts).is_empty());
        for compact in [true, false] {
            let proof = one_case(st, &facts, None, compact);
            assert!(names(st, proof, "Lin.farkas"));
            assert!(k.has_type(st, &l, &proof, &absurd));
        }
    }
}
