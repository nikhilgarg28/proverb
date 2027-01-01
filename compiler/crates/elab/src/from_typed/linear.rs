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
//! shadows ([`eliminate`]). The proof is a certificate that the kernel adds
//! up (`logic.hole.linear.certificate`, [`certificate`]).
//!
//! Terms are read in the store, so two terms are equal when their ids are,
//! and a part that a fact shares many times is one term: every walk here
//! remembers what it found at each id instead of unfolding the sharing.
//!
//! The search is untrusted: the proof is checked before it is proposed, and
//! again where the hole stands.

mod bounding;
mod certificate;
mod eliminate;

use super::binding;
use super::readings::{Readings, Scoped, reading};
use super::term::{self, Along, Tm, bind_var, bool_const, is_const, konst, tm};
use eliminate::Number;
use std::collections::BTreeMap;
use std::ops::Range;
use std::rc::Rc;

use c::terms::{ShapeView, Terms, TmIds, View, mk};
use num_bigint::BigInt;
use num_traits::Zero;
use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::{Inductive, Term};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Store, Sym};

/// The caps (`logic.hole.linear.facts`, `.split`, `.method`): set well
/// above what ordinary code needs.
const FACTS: usize = 64;
const ATOMS: usize = 64;
const SPLITS: usize = 3;
/// A sum of more numerals, atoms and operations is itself an atom.
const TERMS: u32 = 1024;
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
fn spine(st: &Store, t: Tm) -> Option<(&str, TmIds)> {
    term::spine(st, t).map(|(head, _, args)| (head, args))
}

/// The value of a numeral: a literal, or the value of an integer
/// constant's snapshot, `PSigma.fst (PSigma.mk n p)`, which is `n` by a
/// projection of a constructor (the kernel converts the two).
fn numeral(st: &Store, t: Tm) -> Option<Z> {
    match st.tm_view(t) {
        View::Nat { n } => {
            let small = n.number().map(Z::from);
            return small.or_else(|| st.digits(n).parse().ok());
        }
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

/// A term of `Nat` as a linear form, by its place in [`Atoms::exprs`].
type ExprId = usize;

struct Expr {
    kind: Kind,
    /// How many numerals, atoms and operations it is written with.
    size: u32,
}

/// Numerals, atoms, sums, `Nat.succ` and products with a numeral side.
enum Kind {
    Lit(Z),
    Atom(usize),
    Succ(ExprId),
    Add(ExprId, ExprId),
    /// `k * of`, or `of * k` when `right`.
    Mul {
        k: Z,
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
    /// Whether a sum of more than [`TERMS`] is among the atoms.
    too_large: bool,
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
        let mut kind = self.kind(st, t)?;
        let of = |e: &ExprId| self.exprs[*e].size;
        let mut size = match &kind {
            Kind::Lit(_) | Kind::Atom(_) => 1,
            Kind::Succ(a) | Kind::Mul { of: a, .. } => 1 + of(a),
            Kind::Add(a, b) => 1 + of(a) + of(b),
        };
        if size > TERMS {
            self.too_large = true;
            (kind, size) = (Kind::Atom(self.index(t)?), 1);
        }
        self.exprs.push(Expr { kind, size });
        self.seen.insert(t, self.exprs.len() - 1);
        Ok(self.exprs.len() - 1)
    }

    fn kind(&mut self, st: &Store, t: Tm) -> Result<Kind, GaveUp> {
        if let Some(v) = numeral(st, t) {
            return Ok(Kind::Lit(v));
        }
        let Some((head, args)) = spine(st, t) else {
            return Ok(Kind::Atom(self.index(t)?));
        };
        match (head, args.as_slice()) {
            ("Nat.succ", [a]) => Ok(Kind::Succ(self.read(st, *a)?)),
            ("Nat.add", [a, b]) => Ok(Kind::Add(self.read(st, *a)?, self.read(st, *b)?)),
            ("Nat.mul", [a, b]) => {
                let (k, of, right) = if let Some(k) = numeral(st, *a) {
                    (k, *b, false)
                } else if let Some(k) = numeral(st, *b) {
                    (k, *a, true)
                } else {
                    return self.nonlinear(st, t);
                };
                let of = self.read(st, of)?;
                Ok(Kind::Mul { k, of, right })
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

    /// The coefficients of each expression read, by atom, and then its
    /// constant: none where one does not fit. No number is negative.
    fn forms<N: Number>(&self) -> Option<Vec<Vec<N>>> {
        let n = self.terms.len();
        let mut forms: Vec<Vec<N>> = Vec::with_capacity(self.exprs.len());
        for e in &self.exprs {
            let form = match &e.kind {
                Kind::Lit(v) => {
                    let mut form = vec![N::zero(); n + 1];
                    form[n] = N::of(v)?;
                    form
                }
                Kind::Atom(i) => {
                    let mut form = vec![N::zero(); n + 1];
                    form[*i] = N::one();
                    form
                }
                Kind::Succ(a) => {
                    let mut form = forms[*a].clone();
                    form[n] = form[n].checked_add(&N::one())?;
                    form
                }
                Kind::Add(a, b) => (forms[*a].iter().zip(&forms[*b]))
                    .map(|(a, b)| a.checked_add(b))
                    .collect::<Option<_>>()?,
                Kind::Mul { k, of, .. } => {
                    let k = N::of(k)?;
                    (forms[*of].iter())
                        .map(|a| a.checked_mul(&k))
                        .collect::<Option<_>>()?
                }
            };
            if !form.iter().all(N::fits) {
                return None;
            }
            forms.push(form);
        }
        Some(forms)
    }
}

/// `l + by <= r` of two forms as a row, its bound last, if the row may hold
/// its numbers.
fn less<N: Number>(l: &[N], r: &[N], by: N) -> Option<Vec<N>> {
    let mut row: Vec<N> = l
        .iter()
        .zip(r)
        .map(|(a, b)| a.clone() - b.clone())
        .collect();
    let bound = row.last_mut()?;
    *bound = -bound.clone() - by;
    row.iter().all(N::fits).then_some(row)
}

/// A fact of the problem, as the search reads it.
#[derive(Clone, Copy)]
enum Fact {
    /// `s <= t` and its proof.
    Le(Tm, Tm, Tm),
    /// `!(s = t)` and its proof: a split.
    Ne(Tm, Tm, Tm),
}

/// The comparisons a fact states, over `Nat`: `s <= t` facts (with their
/// proofs) and `!(s = t)`. A range (`uW.fits s`) states one too.
fn comparisons(st: &mut Store, h: Tm, prop: Tm) -> Vec<Fact> {
    let mut out = vec![];
    let refuted = term::negation(st, prop);
    let no = refuted.is_some();
    // a range the prelude names: that a const parameter fits `usize`
    if !no
        && let (f, args) = mk::spine(st, prop)
        && let [a] = args[..]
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
#[derive(Clone)]
struct Premise {
    states: Rc<[Fact]>,
    atoms: Rc<[Tm]>,
}

/// The terms in a term that `linear` knows something about, each once.
struct Names {
    /// The atoms it is a sum of: none where it has more than the cap.
    atoms: Vec<Tm>,
    /// The operands of each `Nat.sub a b` anywhere in it.
    subtractions: Vec<(Tm, Tm)>,
}

/// The [`Names`] of each term asked about. No scope changes them.
#[derive(Default)]
struct Named(FxMap<Tm, Rc<Names>>);

impl Named {
    fn of(&mut self, st: &Store, t: Tm) -> Rc<Names> {
        let names = self.0.entry(t).or_insert_with(|| Rc::new(Names::of(st, t)));
        Rc::clone(names)
    }

    /// The names of both sides of a fact.
    fn sides(&mut self, st: &Store, f: Fact) -> [Rc<Names>; 2] {
        let (Fact::Le(s, t, _) | Fact::Ne(s, t, _)) = f;
        [s, t].map(|t| self.of(st, t))
    }
}

impl Names {
    fn of(st: &Store, t: Tm) -> Names {
        let mut atoms = Atoms::default();
        let read = atoms.read(st, t);
        let mut names = Names {
            atoms: read.map_or_else(|_| vec![], |_| atoms.terms),
            subtractions: vec![],
        };
        names.walk(st, t, &mut FxMap::default());
        names
    }

    /// Goes through the calls `t` is made of, each once and before its parts,
    /// from left to right.
    fn walk(&mut self, st: &Store, t: Tm, seen: &mut FxMap<Tm, ()>) {
        let View::App { f, args } = st.tm_view(t) else {
            return;
        };
        if seen.insert(t, ()).is_some() {
            return;
        }
        let args = st.args_items(args);
        if let [of, a] = args[..]
            && is_const(st, f, "Nat.sub")
        {
            self.subtractions.push((of, a));
        }
        for part in [f].into_iter().chain(args) {
            self.walk(st, part, seen);
        }
    }
}

/// What an atom brings by itself.
struct Own {
    facts: Vec<Fact>,
    /// The atoms of the facts, and those the atom is split over.
    atoms: Vec<Tm>,
}

/// What `linear` keeps from one goal to the next: each term's normal
/// reading, its atoms, and what a fact or an atom says.
#[derive(Default)]
pub(super) struct Kept {
    normal: Scoped<Tm, Tm>,
    named: Named,
    own: Scoped<Tm, Rc<Own>>,
    /// By a fact's proof and proposition, what it states, if that is a
    /// comparison.
    premises: Scoped<(Tm, Tm), Option<Premise>>,
}

impl Kept {
    /// Forgets what was read in a scope of more than `len` entries.
    pub(super) fn leave(&mut self, len: usize) {
        self.normal.leave(len);
        self.own.leave(len);
        self.premises.leave(len);
    }
}

/// The scope of one goal as `linear` reads it.
struct Scope<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [(String, c::LogicalTy)],
    read: &'a mut Readings,
    /// The comparisons in scope, once a goal needs them.
    premises: Option<Rc<[Premise]>>,
    /// By index, a premise that a refutation left out: nothing it names was
    /// reached.
    left: Vec<bool>,
    /// Every atom that a refutation reached.
    reached: Reached,
}

/// Terms in the order they are reached, each once.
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

    /// The atoms of both sides of `f`.
    fn note_fact(&mut self, named: &mut Named, st: &Store, f: Fact) {
        for side in named.sides(st, f) {
            self.note(&side.atoms);
        }
    }

    fn any(&self, atoms: &[Tm]) -> bool {
        atoms.iter().any(|a| self.seen.contains_key(a))
    }
}

impl<'a, 'k> Scope<'a, 'k> {
    fn new(
        k: &'a c::kernel::Kernel<'k>,
        l: &'a [(String, c::LogicalTy)],
        read: &'a mut Readings,
    ) -> Self {
        Scope {
            k,
            l,
            read,
            premises: None,
            left: vec![],
            reached: Reached::default(),
        }
    }

    fn premises(&mut self, st: &mut Store) -> Rc<[Premise]> {
        if let Some(found) = &self.premises {
            return Rc::clone(found);
        }
        let mut found = vec![];
        let mut facts = self.read.facts(st, 0).to_vec();
        // `C(n) = C(m)` states `n = m`, as where a match reads back a value
        // that the code has just built.
        let integers = super::search::integers_of_equations(self.k, st, self.l, &facts);
        facts.extend(integers);
        self.address_facts(st, &mut facts);
        for (h, p) in facts {
            found.extend(self.premise(st, h, p));
        }
        self.left = vec![false; found.len()];
        let found: Rc<[Premise]> = found.into();
        self.premises = Some(Rc::clone(&found));
        found
    }

    /// Adds what is known of the address of a place that has bytes, where
    /// `linear` proves that it has some without what is known of any address
    /// (`asm.mem.address`), and that two pointers named for one place have
    /// one address.
    fn address_facts(&self, st: &mut Store, facts: &mut Vec<(Tm, Tm)>) {
        let address = |x: &str| super::addresses::is_address(x);
        if !self.l.iter().any(|(x, _)| address(x)) {
            return;
        }
        let l = super::search::without_facts(st, self.l, address);
        let mut found = vec![];
        for &(h, p) in facts.iter() {
            let mut root = h;
            while let View::App { args, .. } = st.tm_view(root) {
                match st.args_items(args).last() {
                    Some(&last) => root = last,
                    None => break,
                }
            }
            if !mk::as_var(st, root).is_some_and(address) {
                continue;
            }
            if let Some([ty, q, r]) = term::eq_parts(st, p)
                && is_const(st, ty, "Ptr")
            {
                let from = self.k.address_number(st, q);
                let moved = mk::bound(st, 1);
                let to = self.k.address_number(st, moved);
                let body = tm!(st, ["Eq" @[1] ["Nat"] from to]);
                let refl = refl_nat(st, from);
                let same = Along::new(ty, q, r, h).forward(st, body, refl);
                let to = self.k.address_number(st, r);
                found.push((same, tm!(st, ["Eq" @[1] ["Nat"] from to])));
            }
            if let Some((some, then)) = super::search::implication(st, p)
                && let Ok(some) = prove(self.k, st, &l, some)
            {
                let known = mk::app(st, h, some);
                super::search::split_fact(self.k, st, known, then, &mut found);
            }
        }
        facts.extend(found);
    }

    /// What the fact `h` of `p` states, where that is a comparison.
    fn premise(&mut self, st: &mut Store, h: Tm, p: Tm) -> Option<Premise> {
        if let Some(found) = self.read.linear.premises.get((h, p)) {
            return found;
        }
        let mut states = comparisons(st, h, p);
        let mut atoms = Reached::default();
        for f in &mut states {
            *f = self.normal_fact(st, *f);
            atoms.note_fact(&mut self.read.linear.named, st, *f);
        }
        let found = (!states.is_empty()).then(|| Premise {
            states: states.into(),
            atoms: atoms.order.into(),
        });
        let len = self.l.len();
        (self.read.linear.premises).insert(len, (h, p), found.clone());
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
                states: Rc::clone(&premise.states),
                atoms: atoms.order.into(),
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
        if let Some(own) = self.read.linear.own.get(a) {
            return own;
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
                    atoms.note(&self.read.linear.named.of(st, x).atoms);
                }
            }
            Some(("PSigma.fst", args)) if args.len() == 3 => {
                if let Some(value) = self.register_value(st, args[2]) {
                    let refl = refl_nat(st, a);
                    eq_facts(st, a, value, refl, &mut facts);
                }
                self.nat_facts(st, a, &mut facts);
                quotient_facts(st, a, &mut facts);
            }
            _ => {
                self.nat_facts(st, a, &mut facts);
                quotient_facts(st, a, &mut facts);
            }
        }
        for f in &mut facts {
            *f = self.normal_fact(st, *f);
            atoms.note_fact(&mut self.read.linear.named, st, *f);
        }
        let atoms = atoms.order;
        let own = Rc::new(Own { facts, atoms });
        let len = self.l.len();
        self.read.linear.own.insert(len, a, Rc::clone(&own));
        own
    }

    /// The number that a register holding `q.addr()` has, where `t` is
    /// `Ptr.virtual q`: its definition, from the library's address function
    /// (`mem.addr`), is the address modulo `2^64`.
    fn register_value(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        if !matches!(spine(st, t), Some(("Ptr.virtual", _))) {
            return None;
        }
        let made = self.k.unfold_head(st, self.l, &t, "Ptr.virtual")?;
        match spine(st, made) {
            Some(("PSigma.mk", args)) if args.len() == 4 => Some(args[2]),
            _ => None,
        }
    }

    /// The facts reached from `start`'s atoms over the comparisons in scope,
    /// and each reached atom's own facts ([`Self::own`]), until no new atom
    /// is reached.
    fn reach(&mut self, st: &mut Store, start: Vec<Fact>) -> Result<Vec<Fact>, GaveUp> {
        let premises = self.premises(st);
        let mut reached = Reached::default();
        let mut taken: Vec<Fact> = vec![];
        let given = start.len();
        for f in start {
            reached.note_fact(&mut self.read.linear.named, st, f);
            taken.push(f);
        }
        // A goal with no atoms (`False`) reaches every comparison in scope.
        if reached.order.is_empty() {
            for premise in premises.iter() {
                reached.note(&premise.atoms);
            }
        }
        // Where the facts of each premise are among those taken.
        let mut considered = vec![];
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
                        reached.note(&premise.atoms);
                        let from = taken.len();
                        taken.extend(premise.states.iter());
                        considered.push(from..taken.len());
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
        if considered.len() <= FACTS && reached.order.len() <= ATOMS {
            return Ok(taken);
        }
        // The limit counts facts in scope that can help. What an atom brings
        // by itself is bounded by the limit on atoms.
        let useful = bounding::useful(st, &mut self.read.linear.named, &taken, given);
        let helping = |of: &&Range<usize>| useful[of.start..of.end].contains(&true);
        if considered.iter().filter(helping).count() > FACTS {
            return Err(GaveUp::Cap("facts", FACTS));
        }
        let mut useful = useful.into_iter();
        taken.retain(|_| useful.next() == Some(true));
        Ok(taken)
    }

    /// `t` read as the kernel reads it: a field of a snapshot as the kernel's
    /// projection of it ([`c::kernel::Kernel::as_read`]), and every field of a
    /// value written out as that field, inside out (`projected`). The kernel
    /// computes `t` to it, so a fact or goal read this way has the same proof
    /// (`core.model`), and atoms that differ only so are one atom.
    fn normal(&mut self, st: &mut Store, t: Tm) -> Tm {
        if let Some(r) = self.read.linear.normal.get(t) {
            return r;
        }
        let r = match st.tm_view(t) {
            View::App { f, args } => {
                let f = self.normal(st, f);
                let args = st.args_items(args).into_iter();
                let args: TmIds = args.map(|a| self.normal(st, a)).collect();
                let t = mk::apps(st, f, args);
                // A redex reads as what it reduces to, so that one value is
                // one atom however a contract instantiated it:
                // `(fun x => model x) v` is the model of `v`.
                if let View::Lam { .. } = st.tm_view(f) {
                    let t = term::beta_head(st, t);
                    self.normal(st, t)
                } else {
                    self.computed(st, t)
                }
            }
            // A field, a snapshot type and a function (a model function, as
            // a contract writes it) read as the kernel reads them
            // (`core.model`): the kernel computes each to that form, so
            // atoms that differ only so are one atom. So does a model that
            // is a number, as a generic contract writes it: a goal states
            // the number itself. The model of a struct stays as written:
            // the facts in scope state it so, and the kernel's form of one
            // unfolds the fields under it.
            View::Field { .. } | View::ShapeTy { .. } => self.as_read(st, t),
            // A function reads so too, its redexes reduced: a contract
            // instantiated at a type whose model is made of its fields'
            // models holds one for each field, a goal does not. Reducing
            // `(fun x => model x) y` can write the model of a `y` whose
            // binder the kernel reads as no snapshot. It is read first then,
            // which leaves no model written.
            View::Lam { .. } => {
                let reduced = term::beta_all(st, t);
                let read = self.k.as_read(st, self.l, &reduced);
                match read.or_else(|| self.k.as_read(st, self.l, &t)) {
                    Some(r) if r != reduced && r != t => self.normal(st, r),
                    _ => reduced,
                }
            }
            View::Model { r, .. } if is_const(st, r, "Nat") => self.as_read(st, t),
            // The model of a written variant is that variant's case.
            View::Model { t: value, .. }
                if matches!(st.tm_view(term::head(st, value)), View::Variant { .. }) =>
            {
                match self.k.reduce_head(st, self.l, &t) {
                    Some(r) => self.normal(st, r),
                    None => t,
                }
            }
            View::Cases { .. } => match self.k.reduce_head(st, self.l, &t) {
                Some(r) => self.normal(st, r),
                None => t,
            },
            // A variable defined as another one, as a captured local is, is
            // that one: the kernel reads it so (zeta), and facts about either
            // name one atom.
            View::Var { x } => match alias(st, self.l, x) {
                Some(y) => self.normal(st, y),
                None => t,
            },
            _ => t,
        };
        self.read.linear.normal.insert(self.l.len(), t, r);
        r
    }

    /// [`Self::normal`] of `t` as the kernel reads it, or `t` when the
    /// kernel reads it as it is.
    fn as_read(&mut self, st: &mut Store, t: Tm) -> Tm {
        match self.k.as_read(st, self.l, &t) {
            Some(r) if r != t => self.normal(st, r),
            _ => t,
        }
    }

    /// The application `t` of normal parts, with projections, powers of
    /// two and known layout measurements computed.
    fn computed(&mut self, st: &mut Store, t: Tm) -> Tm {
        // A known size or alignment can be a coefficient (mach.value.size).
        // Ask the kernel for its number, including the oversized case.
        // Leave an open layout intact so it can still be a shared atom.
        if let Some(("Layout.size" | "Layout.align", args)) = spine(st, t)
            && args.len() == 2
            && let Some(value) = self.k.whnf(st, self.l, &t)
            && matches!(st.tm_view(value), View::Nat { .. })
        {
            return value;
        }
        // ops.by.prop allows pow2 at a numeral, including the public std
        // wrapper. Its name only selects a candidate. Require conversion in
        // this context, without opening arbitrary client definitions.
        if let Some([a]) = term::args_of(st, t, "foundation::logical::pow2")
            && let Some(value) = power_of_two(st, a)
        {
            let value = num(st, value);
            if self.k.same(st, self.l, &t, &value) {
                return value;
            }
        }
        if let Some(held) = register_read(self.k, st, self.l, t) {
            return self.normal(st, held);
        }
        if let Some(value) = layout_number(self.k, st, self.l, t) {
            return value;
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
        let is_model = |a: &Tm| matches!(st.tm_view(*a), View::Model { .. });
        let (f, mut args) = mk::spine(st, t);
        let name = mk::as_const(st, f)?;
        if c::snaps::eliminates(name).is_none() || !args.iter().any(is_model) {
            return None;
        }
        let of = Eliminator::named(self.k, st, name)?.of();
        let model = args.get_mut(of).filter(|a| is_model(a))?;
        *model = self.as_read(st, *model);
        let field = mk::apps(st, f, args);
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
        let (number, field) = (head == "PSigma.fst", c::snaps::eliminates(head).is_some());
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
        // A generic layout need not reduce to a numeral. Its stored bound
        // and power-of-two alignment still apply, including at stride zero.
        if matches!(head, "Layout.size" | "Layout.align")
            && let [max, layout] = args[..]
        {
            let size_query = head == "Layout.size";
            let size = tm!(st, ["Layout.size" max layout]);
            let align = tm!(st, ["Layout.align" max layout]);
            let size_bound = tm!(st, ["Nat.le" size max]);
            let end = tm!(st, ["Nat.succ" max]);
            let align_bound = tm!(st, ["Nat.le" align end]);
            let facts = tm!(st, ["Layout.fits" max layout]);
            if size_query {
                let proof = tm!(st, ["And.left" size_bound align_bound facts]);
                taken.push(Fact::Le(a, max, proof));
            } else {
                let proof = tm!(st, ["And.right" size_bound align_bound facts]);
                taken.push(Fact::Le(a, end, proof));
                let positive = tm!(st, ["Nat.pow2_pos" ["Layout.log" max layout]]);
                taken.push(Fact::Le(num(st, 1), a, positive));
            }
            return;
        }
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

/// How a constant takes a value apart.
pub(super) enum Eliminator<'p> {
    /// The first or the second part of a pair.
    Part(usize),
    /// The field at a place of a struct's snapshot.
    Field(&'p c::snaps::SnapDecl, usize),
    /// A match on a value of the type, whose cases may take what is known of
    /// its parts.
    Match { of: &'p Inductive, hypotheses: bool },
}

impl<'p> Eliminator<'p> {
    pub(super) fn named(k: &c::kernel::Kernel<'p>, st: &Store, name: &str) -> Option<Self> {
        if let Some(part) = ["PSigma.fst", "PSigma.snd"].iter().position(|p| *p == name) {
            return Some(Self::Part(part));
        }
        let decl = c::snaps::owner(name).and_then(|name| k.types().snap(name));
        if let Some(d) = decl
            && let Some(i) = d.read_by(st, name)
        {
            return Some(Self::Field(d, i));
        }
        let (of, by) = c::snaps::Eliminator::read(name)?;
        let of = k.inductive(of)?;
        // a type with indices is matched on after its value's
        (!indexed(of)).then_some(Self::Match {
            of,
            hypotheses: by.hypotheses(),
        })
    }

    /// Which argument the value is.
    pub(super) fn of(&self) -> usize {
        match self {
            Self::Part(_) => 2,
            Self::Field(d, _) => d.params.len(),
            Self::Match { of, .. } => of.params as usize + 1 + of.ctors.len(),
        }
    }
}

/// Whether the type `ind` has arguments that its constructors choose.
fn indexed(ind: &Inductive) -> bool {
    let (mut ty, mut taken): (&Term, u32) = (&ind.r#type, 0);
    while let Term::Pi { body, .. } = ty {
        (ty, taken) = (body, taken + 1);
    }
    taken > ind.params
}

/// `t` one projection step on: `fst (mk x y)` is `x` and `snd (mk x y)` is
/// `y`, and a recursor at a constructor of an inductive type of the program
/// is that constructor's case at its fields (iota, which the kernel's
/// conversion confirms). So is a field read from a struct's snapshot written
/// out, and case analysis that is a definition ([`c::snaps::Eliminator`]).
/// `None` for a constructor with a field of the type itself, whose case
/// also takes the recursor there.
pub(super) fn projected(k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm) -> Option<Tm> {
    let (head, args) = spine(st, t)?;
    let by = Eliminator::named(k, st, head)?;
    let (ctor, fields) = spine(st, *args.get(by.of())?)?;
    let read = match by {
        Eliminator::Part(part) => {
            (ctor == "PSigma.mk" && fields.len() == 4).then(|| fields[2 + part])?
        }
        Eliminator::Field(d, i) => {
            (ctor == d.ctor("mk")).then(|| fields.get(d.params.len() + i).copied())??
        }
        Eliminator::Match { of, hypotheses } => {
            let j = of.ctors.iter().position(|c| c.name == ctor)?;
            let params = of.params as usize;
            if fields.len() < params || hypotheses && recursive(of, j) {
                return None;
            }
            let mut case = args[params + 1 + j];
            for field in &fields[params..] {
                let View::Lam { domain, body } = st.tm_view(case) else {
                    return None;
                };
                let field = as_typed(st, domain, *field);
                case = c::terms::instantiate(st, body, field);
            }
            case
        }
    };
    // what is read may be a function, and applied at once
    Some(mk::apps(st, read, args[by.of() + 1..].iter().copied()))
}

/// `value` as a value of the type `ty`. The kernel writes a tuple as nested
/// pairs, and a term reads the fields only of a value whose type names them,
/// so a tuple's pairs are written as its fields' values.
fn as_typed(st: &mut Store, ty: Tm, value: Tm) -> Tm {
    fn tuple(st: &mut Store, ty: Tm, value: Tm) -> Option<Tm> {
        let View::ShapeTy { s } = st.tm_view(ty) else {
            return None;
        };
        let ShapeView::Record { fields, .. } = st.shape_view(s) else {
            return None;
        };
        let (mut values, mut pairs) = (vec![], value);
        for (_, field) in st.parts_items(fields) {
            let ("PSigma.mk", args) = spine(st, pairs)? else {
                return None;
            };
            let [_, _, first, rest] = args[..] else {
                return None;
            };
            let ty = mk::shape_ty(st, field);
            // a type that names a field before it keeps its value's pairs
            values.push(match term::has_loose(st, ty) {
                true => first,
                false => as_typed(st, ty, first),
            });
            pairs = rest;
        }
        Some(mk::record(st, s, &values))
    }
    tuple(st, ty, value).unwrap_or(value)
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
    let mut ty: &Term = &ind.ctors[j].r#type;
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
    // In a text snapshot the bound is paired with a UTF-8 proof.
    let (length_fact, paired) = match spine(st, body) {
        Some(("And", args)) if let [fits, valid] = args[..] => (fits, Some(valid)),
        _ => (body, None),
    };
    match st.tm_view(length_fact) {
        View::App { f: fits, args }
            if let [len] = st.args_items(args)[..]
                && of_bound(st, len) =>
        {
            if let Some(bound) = unsigned_range_bound(st, fits) {
                let snd = second(st, s, [ty, fam, r]);
                let snd = if let Some(valid) = paired {
                    let p = c::terms::instantiate(st, length_fact, s);
                    let q = c::terms::instantiate(st, valid, s);
                    tm!(st, ["And.left" p q snd])
                } else {
                    snd
                };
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

/// Whether the model `t` is written out: a struct, or a case of an enum or
/// a union.
fn written_out(st: &Store, t: Tm) -> bool {
    let of_record = |t| matches!(st.tm_view(t), View::Record { .. });
    matches!(st.tm_view(t), View::Model { t, .. } if of_record(t))
        || term::head_const(st, t).is_some_and(|name| name.contains(".model."))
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

/// A subtraction `a - b` that the facts name and don't say the value of.
struct Subtraction {
    a: Tm,
    b: Tm,
    /// `a - b` and `a - b + b`.
    diff: Tm,
    sum: Tm,
}

/// The first subtraction whose two cases are not facts yet.
fn open_subtraction(st: &mut Store, named: &mut Named, facts: &[Fact]) -> Option<Subtraction> {
    let (zero, mut seen, mut all) = (num(st, 0), FxMap::default(), vec![]);
    for f in facts.iter().filter(|f| matches!(f, Fact::Le(..))) {
        for side in named.sides(st, *f) {
            let mut new = side.subtractions.clone();
            new.retain(|of| seen.insert(*of, ()).is_none());
            all.extend(new);
        }
    }
    all.into_iter().find_map(|(a, b)| {
        let diff = tm!(st, ["Nat.sub" a b]);
        let sum = add(st, diff, b);
        let known = |f: &Fact| {
            matches!(f, Fact::Le(s, t, _)
                if (*s, *t) == (sum, a) || (*s, *t) == (diff, zero))
        };
        (!facts.iter().any(known)).then_some(Subtraction { a, b, diff, sum })
    })
}

/// `x <= y` for the `goal`, whose denial is the first of the facts, or
/// `False` without one. Where the facts do not show it as they are, splits on
/// a `Nat` subtraction or else on a `!=` fact (at most `SPLITS` deep): most
/// proofs need no split, and each doubles the work.
fn cases(
    st: &mut Store,
    named: &mut Named,
    facts: Vec<Fact>,
    goal: Option<(Tm, Tm)>,
    splits: usize,
    fresh: &mut usize,
) -> Result<Tm, GaveUp> {
    let given = &facts[usize::from(goal.is_some())..];
    let stopped = match certificate::prove(st, given, goal) {
        Ok(proof) => return Ok(proof),
        Err(stopped) => stopped,
    };
    let body = if let Some(open) = open_subtraction(st, named, &facts) {
        split_subtraction(st, named, facts, open, splits, fresh)?
    } else {
        let ne = next_ne(st, &facts).ok_or(stopped)?;
        split_unequal(st, named, facts, ne, splits, fresh)?
    };
    match goal {
        Some((x, y)) => not_above(st, x, y, body),
        None => Ok(body),
    }
}

/// `False` from `s < t` and from `t < s`, for the fact `s != t`.
fn split_unequal(
    st: &mut Store,
    named: &mut Named,
    mut facts: Vec<Fact>,
    (s, t, h): (Tm, Tm, Tm),
    splits: usize,
    fresh: &mut usize,
) -> Result<Tm, GaveUp> {
    if splits >= SPLITS {
        return Err(GaveUp::Cap("splits", SPLITS));
    }
    // Another `!=` of the same two terms says no more.
    facts.retain(|f| !matches!(f, Fact::Ne(a, b, _) if (*a, *b) == (s, t) || (*a, *b) == (t, s)));
    let mut branch = |st: &mut Store, s: Tm, t: Tm| -> Result<Tm, GaveUp> {
        let below = succ(st, s);
        *fresh += 1;
        let x = format!("$lin.h{fresh}");
        let mut fs = facts.clone();
        fs.push(Fact::Le(below, t, mk::var(st, &x)));
        let body = cases(st, named, fs, None, splits + 1, fresh)?;
        let domain = le(st, below, t);
        lam(st, domain, &x, body)
    };
    let k1 = branch(st, s, t)?;
    let k2 = branch(st, t, s)?;
    Ok(tm!(st, ["Lin.split_ne" s t h k1 k2]))
}

/// `False` from `b <= a`, where `a - b + b` is `a`, and from `a < b`, where
/// `a - b` is 0.
fn split_subtraction(
    st: &mut Store,
    named: &mut Named,
    facts: Vec<Fact>,
    Subtraction { a, b, diff, sum }: Subtraction,
    splits: usize,
    fresh: &mut usize,
) -> Result<Tm, GaveUp> {
    if splits >= SPLITS {
        return Err(GaveUp::Cap("splits", SPLITS));
    }
    let zero = num(st, 0);
    *fresh += 1;
    let (h1, e1) = (format!("$lin.h{fresh}"), format!("$lin.e{fresh}"));
    let (h, e) = (mk::var(st, &h1), mk::var(st, &e1));
    let known = (facts.iter())
        .find(|f| matches!(f, Fact::Le(s, t, _) if (*s, *t) == (b, a)))
        .copied();
    let mut fs = facts.clone();
    if known.is_none() {
        fs.push(Fact::Le(b, a, h));
    }
    eq_facts(st, sum, a, e, &mut fs);
    let body = cases(st, named, fs, None, splits + 1, fresh)?;
    let (above, equal) = (le(st, b, a), tm!(st, ["Eq" @[1] ["Nat"] sum a]));
    let body = lam(st, equal, &e1, body)?;
    let k1 = lam(st, above, &h1, body)?;
    *fresh += 1;
    let (h2, e2) = (format!("$lin.h{fresh}"), format!("$lin.e{fresh}"));
    let (h, e) = (mk::var(st, &h2), mk::var(st, &e2));
    let below = succ(st, a);
    // a fact `b <= a` alone refutes this case
    let mut fs = known.map_or(facts, |known| vec![known]);
    fs.push(Fact::Le(below, b, h));
    if known.is_none() {
        let at_most = tm!(st, ["Nat.le_of_eq'" diff zero e]);
        fs.push(Fact::Le(diff, zero, at_most));
    }
    let body = cases(st, named, fs, None, splits + 1, fresh)?;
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
    let forms = atoms.forms::<i128>()?;
    let row = |a: ExprId, b: ExprId| {
        let mut row = less(&forms[a], &forms[b], 0)?;
        eliminate::round(&mut row);
        let bound = row.pop()?;
        Some((row, bound))
    };
    // the strongest bound on each sum of atoms
    let mut bounds: BTreeMap<Vec<i128>, i128> = BTreeMap::new();
    for (a, b) in ordered {
        let (e, r) = row(a, b)?;
        let bound = bounds.entry(e).or_insert(r);
        *bound = r.min(*bound);
    }
    unequal.into_iter().find_map(|(ne, (a, b))| {
        let implied = |(e, r): (Vec<i128>, i128)| {
            // an atom is at least 0
            let natural = r >= 0 && e.iter().all(|v| *v <= 0);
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

/// The number of bytes or the alignment `t` of a type whose layout is known
/// (`mach.value`), as the kernel computes it.
fn layout_number(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    let (name, args) = spine(st, t)?;
    if !matches!(name, "Layout.size" | "Layout.align") || args.len() != 2 {
        return None;
    }
    let value = k.whnf(st, l, &t)?;
    numeral(st, value).map(|n| num(st, n))
}

/// What the read `r.get()` of a register or flag gives where `r` is `Set(e)`
/// written out: `e` (`asm.reg.facts`), a read of its lowest bytes, `r.u32()`,
/// a remainder of `r.get()`, and that of an address: its sum
/// (`asm.mem.address.number`). The name only selects a candidate: the
/// kernel computes the read.
fn register_read(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: Tm,
) -> Option<Tm> {
    let (name, args) = spine(st, t)?;
    if !(name.starts_with("foundation::arch::")
        && ["get", "u32", "u16", "u8"].contains(&name.rsplit("::").next()?)
        && args.last().is_some_and(|r| written_out(st, *r)))
    {
        return None;
    }
    let name = name.to_string();
    k.unfold_head(st, l, &t, &name)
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
    reading(k, st, l, |read, st| {
        let mut scope = Scope::new(k, l, read);
        let goal = scope.normal(st, goal);
        match scope.prove(st, goal) {
            // The facts that name what the goal names come first, and most
            // proofs need no more. Every further fact has a cost, and could
            // pass a limit that they stay under.
            Err(_) if scope.follow(st) => scope.prove(st, goal),
            found => found,
        }
    })
}

impl Scope<'_, '_> {
    /// A proof of `goal`, as [`Self::normal`] reads it.
    fn prove(&mut self, st: &mut Store, goal: Tm) -> Result<Tm, GaveUp> {
        let proof = self.build(st, goal)?;
        let goal = c::LogicalTy::Ty { r#type: goal };
        (self.k.has_type(st, self.l, &proof, &goal).then_some(proof)).ok_or(GaveUp::NotImplied)
    }

    /// `False` from the facts reached from `start`.
    fn absurd(
        &mut self,
        st: &mut Store,
        mut start: Vec<Fact>,
        fresh: &mut usize,
    ) -> Result<Tm, GaveUp> {
        for f in &mut start {
            *f = self.normal_fact(st, *f);
        }
        let facts = self.reach(st, start)?;
        cases(st, &mut self.read.linear.named, facts, None, 0, fresh)
    }

    /// `x <= y`, from the facts reached from its denial.
    fn at_most(&mut self, st: &mut Store, x: Tm, y: Tm, fresh: &mut usize) -> Result<Tm, GaveUp> {
        let [x, y] = [x, y].map(|t| self.normal(st, t));
        let denied = vec![negated(st, x, y)];
        let facts = self.reach(st, denied)?;
        cases(
            st,
            &mut self.read.linear.named,
            facts,
            Some((x, y)),
            0,
            fresh,
        )
    }

    fn build(&mut self, st: &mut Store, goal: Tm) -> Result<Tm, GaveUp> {
        let fresh = &mut 0;
        // `@false`, `false === true`: as `False`.
        if goal == tm!(st, ["Eq" @[1] ["Bool"] ["Bool.false"] ["Bool.true"]]) {
            let absurd = self.absurd(st, vec![], fresh)?;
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
            let body = self.absurd(st, start, fresh)?;
            // Sharing an atom with an inconsistent pair puts both facts
            // in reach. Their contradiction alone cannot deny the equality.
            if !body.any_var(st, &|x| x == NEGATED) {
                return Err(GaveUp::NotImplied);
            }
            return lam(st, domain, NEGATED, body);
        }
        let Some((head, args)) = spine(st, goal) else {
            return Err(GaveUp::NotImplied);
        };
        match (head, args.as_slice()) {
            ("False", []) => self.absurd(st, vec![], fresh),
            ("Nat.le", &[x, y]) => self.at_most(st, x, y, fresh),
            ("Eq", &[ty, x, y]) if is_nat(st, ty) => {
                let p = self.at_most(st, x, y, fresh)?;
                let q = self.at_most(st, y, x, fresh)?;
                Ok(tm!(st, ["Nat.le_antisymm'" x y p q]))
            }
            // On `Int`, the same goal over the parts (`Lin.pn_le` and the
            // rest).
            ("Int.le", &[x, y]) => {
                let (l, r) = int_sides(st, x, y);
                let p = self.at_most(st, l, r, fresh)?;
                Ok(tm!(st, ["Lin.pn_le" x y p]))
            }
            ("Int.lt", &[x, y]) => {
                let (l, r) = int_sides(st, x, y);
                let l = succ(st, l);
                let p = self.at_most(st, l, r, fresh)?;
                Ok(tm!(st, ["Lin.pn_lt" x y p]))
            }
            ("Eq", &[ty, x, y]) if is_int(st, ty) => {
                let (l, r) = int_sides(st, x, y);
                let p = self.at_most(st, l, r, fresh)?;
                let q = self.at_most(st, r, l, fresh)?;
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
    pub(super) use c::tree::{apps, id, nat, var};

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
    use super::{Fact, GaveUp, Named, Scope, Store, c, certificate, mk, reading};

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
        let proof = certificate::prove(st, &facts, None).unwrap();
        assert!(names(st, proof, "sum15"));
    }

    /// The proof of `False` from `facts` over `x` and `y`, which the kernel
    /// takes with them and with no `refused` fact in the place of its own.
    fn proves(facts: &[[c::TmTree; 2]], refused: &[(usize, [c::TmTree; 2])]) {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let scope = |st: &mut _, facts: &[[c::TmTree; 2]]| {
            let mut l = vec![
                ("x".into(), prop(st, &nat_ty())),
                ("y".into(), prop(st, &nat_ty())),
            ];
            for (i, [a, b]) in facts.iter().enumerate() {
                l.push((format!("h{i}"), prop(st, &le(a.clone(), b.clone()))));
            }
            l
        };
        let mut read = vec![];
        for (i, [a, b]) in facts.iter().enumerate() {
            read.push(fact(st, a, b, &format!("h{i}")));
        }
        let proof = certificate::prove(st, &read, None).unwrap();
        let goal = prop(st, &konst("False"));
        let l = scope(st, facts);
        assert!(k.has_type(st, &l, &proof, &goal));
        for (i, other) in refused {
            let mut facts = facts.to_vec();
            facts[*i] = other.clone();
            let l = scope(st, &facts);
            assert!(!k.has_type(st, &l, &proof, &goal));
        }
    }

    #[test]
    fn a_certificate_holds_of_its_own_facts_only() {
        // 2*x + y <= 5 and 3 <= x: the second is scaled by two.
        let left = add(twice(var("x")), var("y"));
        let (first, second) = ([left, nat(5)], [nat(3), var("x")]);
        proves(&[first, second], &[(1, [nat(2), var("x")])]);
    }

    #[test]
    fn a_certificate_rounds_what_its_coefficients_share() {
        // 2*x <= 5 and 5 <= 2*x: x <= 2 and 3 <= x.
        let twice = twice(var("x"));
        proves(
            &[[twice.clone(), nat(5)], [nat(5), twice.clone()]],
            &[(1, [nat(4), twice])],
        );
    }

    #[test]
    fn large_numbers_have_certificates_up_to_the_limit() {
        let big = |bits: u32| c::TmTree::Nat {
            n: (num_bigint::BigInt::from(1) << bits).to_string(),
        };
        // 2^n * x <= y and y + 1 <= 2^n * x.
        let facts = |bits| {
            let x = apps(konst("Nat.mul"), [big(bits), var("x")]);
            [[x.clone(), var("y")], [succ(var("y")), x]]
        };
        for bits in [1, 126, 127, 128, 500] {
            proves(&facts(bits), &[(1, [var("y"), nat(0)])]);
        }
        let st = &mut c::new_store();
        let facts = facts(600).map(|[a, b]| fact(st, &a, &b, "h"));
        let stopped = certificate::prove(st, &facts, None);
        assert_eq!(stopped, Err(GaveUp::Cap("coefficient bits", 512)));
    }

    /// `x != v` from `x < y`, with `v` defined as `y`: the two sides of the
    /// equation are read as the facts in scope are.
    #[test]
    fn a_refused_equation_is_read_through_definitions() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let n = prop(st, &nat_ty());
        let below = prop(st, &le(succ(var("x")), var("y")));
        let v = c::LogicalTy::Defined {
            r#type: std::sync::Arc::new(n.clone()),
            value: id(st, &var("y")),
        };
        let l = [("x", n.clone()), ("y", n), ("v", v), ("h", below)];
        let l = l.map(|(x, a)| (x.to_owned(), a));
        let equal = apps(c::tree::c("Eq", &[1]), [nat_ty(), var("x"), var("v")]);
        let (equal, absurd) = (id(st, &equal), id(st, &konst("False")));
        let goal = mk::pi(st, equal, absurd);
        assert!(super::prove(&k, st, &l, goal).is_ok());
    }

    /// A subtraction is split into its cases only where the proof needs one.
    #[test]
    fn a_subtraction_is_split_only_where_the_proof_needs_its_cases() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (a, b, d) = (var("a"), var("b"), var("d"));
        let diff = apps(konst("Nat.sub"), [a.clone(), b.clone()]);
        let mut l: Vec<_> = ["a", "b", "d"]
            .map(|x| (x.to_owned(), prop(st, &nat_ty())))
            .into();
        l.push(("small".into(), prop(st, &le(diff.clone(), d.clone()))));
        l.push(("far".into(), prop(st, &le(d, nat(9)))));
        let splits = |st: &mut Store, l: &[(String, c::LogicalTy)], goal: c::TmTree| {
            let goal = id(st, &goal);
            let proof = super::prove(&k, st, l, goal).unwrap();
            assert!(k.has_type(st, l, &proof, &c::LogicalTy::Ty { r#type: goal }));
            names(st, proof, "Lin.split_sub")
        };
        // these follow for any `a - b`
        assert!(!splits(st, &l, le(diff.clone(), nat(9))));
        let more = add(diff.clone(), b.clone());
        assert!(!splits(st, &l, le(more.clone(), add(nat(9), b.clone()))));
        // these need the cases
        assert!(splits(st, &l, le(diff, a.clone())));
        assert!(splits(st, &l, le(a.clone(), more.clone())));
        // and this also a fact, which refutes one of them
        let within = le(b, a.clone());
        l.push(("within".into(), prop(st, &within)));
        assert!(splits(st, &l, le(more, a)));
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
        let facts = reading(&k, st, &l, |read, st| {
            let mut scope = Scope::new(&k, &l, read);
            scope.reach(st, vec![assumed]).unwrap()
        });
        let none = |f: &Fact| {
            let mut sides = Named::default().sides(st, *f).into_iter();
            sides.all(|side| side.subtractions.is_empty())
        };
        assert!(facts.iter().all(none));
        let proof = certificate::prove(st, &facts, None).unwrap();
        assert!(k.has_type(st, &l, &proof, &absurd));
    }
}
