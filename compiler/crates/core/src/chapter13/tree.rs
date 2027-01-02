//! Terms built as trees: the notation for the fixed formulas the checker
//! states (integer snapshots, primitive results and bounds). A formula is
//! built whole and then put in the store once ([`id`]); code that reads or
//! rewrites terms works on store ids ([`super::terms`]).

use super::Integer;
use super::TmTree as Tm;
use super::kernel::{int_parts, kapps, kc, knat, numeral_le};
use super::terms::{TmId, intern};
use crate::proof_kernel::{Level, Term};
use crate::shared::SharedTerm;
use proverb_store::terms::Store;
use std::collections::BTreeSet;
use std::sync::Arc;

/// The tree in the store.
pub fn id(st: &mut Store, t: &Tm) -> TmId {
    intern(st, t).expect("a built term fits the store")
}

/// The variable `x`.
pub fn var(x: &str) -> Tm {
    Tm::Var { x: x.to_string() }
}

/// The bound variable `i`.
pub fn bound(i: u32) -> Tm {
    Tm::Bound { i }
}

pub fn lam(domain: Tm, body: Tm) -> Tm {
    Tm::Lam {
        domain: Arc::new(domain),
        body: Arc::new(body),
    }
}

/// A constant at the caller's level expressions.
pub fn at_levels(name: &str, levels: impl Into<Vec<crate::proof_kernel::Level>>) -> Tm {
    Tm::Const {
        name: name.to_owned(),
        levels: levels.into(),
    }
}

pub fn c(name: &str, levels: &[u32]) -> Tm {
    Tm::Const {
        name: name.to_string(),
        levels: levels.iter().copied().map(Into::into).collect(),
    }
}

pub fn app(f: Tm, a: Tm) -> Tm {
    Tm::App {
        f: Arc::new(f),
        a: Arc::new(a),
    }
}

pub fn apps(f: Tm, xs: impl IntoIterator<Item = Tm>) -> Tm {
    xs.into_iter().fold(f, app)
}

pub fn unit_ty() -> Tm {
    c("PUnit", &[1])
}

pub fn bool_ty() -> Tm {
    c("Bool", &[])
}

/// A closed kernel term as a term of the logic.
pub fn embed(t: &Term) -> Tm {
    match t {
        Term::Sort { level } => Tm::Sort { u: level.clone() },
        Term::Bound { index } => Tm::Bound { i: *index },
        Term::Constant { name, levels } => Tm::Const {
            name: name.clone(),
            levels: levels.clone(),
        },
        Term::App { r#fn, arg } => app(embed(r#fn), embed(arg)),
        Term::Lam { domain, body } => Tm::Lam {
            domain: Arc::new(embed(domain)),
            body: Arc::new(embed(body)),
        },
        Term::Pi { domain, body } => Tm::Pi {
            domain: Arc::new(embed(domain)),
            body: Arc::new(embed(body)),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Tm::LetE {
            ty: Arc::new(embed(r#type)),
            value: Arc::new(embed(value)),
            body: Arc::new(embed(body)),
        },
        Term::Nat { value } => Tm::Nat { n: value.clone() },
    }
}

/// The snapshot type of an integer type, as a term.
pub fn int_ty(width: u32, signed: bool) -> Tm {
    match int_parts(width, signed) {
        Ok((domain, range)) => embed(&kapps(kc("PSigma", &[1, 0]), [domain, range])),
        Err(e) => Tm::Unrepresented { what: e },
    }
}

/// A character carries its scalar range, including the surrogate gap.
/// Only its code point is visible in the model.
pub fn scalar_prop(x: Tm) -> Tm {
    and_prop(nat_le(x.clone(), nat(0x10FFFF)), scalar_side(x))
}
pub fn scalar_side(x: Tm) -> Tm {
    apps(
        c("Or", &[]),
        [nat_le(x.clone(), nat(0xD7FF)), nat_le(nat(0xE000), x)],
    )
}
pub fn char_range() -> Tm {
    lam(c("Nat", &[]), scalar_prop(Tm::Bound { i: 0 }))
}
pub fn char_ty() -> Tm {
    apps(c("PSigma", &[1, 0]), [c("Nat", &[]), char_range()])
}
pub fn char_model(x: Tm) -> Tm {
    apps(c("PSigma.fst", &[1, 0]), [c("Nat", &[]), char_range(), x])
}
pub fn char_snap(x: Tm, h: Tm) -> Tm {
    apps(c("PSigma.mk", &[1, 0]), [c("Nat", &[]), char_range(), x, h])
}
pub fn char_const(n: u128) -> Tm {
    let bound = |a, b| embed(&super::kernel::numeral_le(a, b));
    let (ctor, pf) = if n <= 0xD7FF {
        ("Or.inl", bound(n, 0xD7FF))
    } else {
        ("Or.inr", bound(0xE000, n))
    };
    let side = apps(
        c(ctor, &[]),
        [nat_le(nat(n), nat(0xD7FF)), nat_le(nat(0xE000), nat(n)), pf],
    );
    let proof = apps(
        c("And.intro", &[]),
        [
            nat_le(nat(n), nat(0x10FFFF)),
            scalar_side(nat(n)),
            bound(n, 0x10FFFF),
            side,
        ],
    );
    char_snap(nat(n), proof)
}

/// The snapshot of an integer constant. A value out of range gives a term the
/// kernel rejects.
pub fn int_const(value: Integer, width: u32, signed: bool) -> Tm {
    let (domain, range) = match int_parts(width, signed) {
        Ok(parts) => parts,
        Err(e) => return Tm::Unrepresented { what: e },
    };
    let bits = if signed { width - 1 } else { width };
    let max = if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let (v, magnitude) = if signed {
        if !value.is_negative() {
            (
                kapps(kc("Int.ofNat", &[]), [knat(value.magnitude())]),
                value.magnitude(),
            )
        } else {
            let n = value.magnitude() - 1;
            (kapps(kc("Int.negSucc", &[]), [knat(n)]), n)
        }
    } else {
        let n = value.to_u128().unwrap_or(0);
        (knat(n), n)
    };
    embed(&kapps(
        kc("PSigma.mk", &[1, 0]),
        [domain, range, v, numeral_le(magnitude, max)],
    ))
}

/// The proof that the literal const argument `n` fits a `usize` of `width`
/// bits (`Kernel.constVarTerms`).
pub fn const_fits(width: u32, n: u64) -> Tm {
    let max = super::kernel::usize_max(width);
    embed(&numeral_le(u128::from(n), max))
}

/// The proposition that the number `n` fits a `usize` of `width` bits.
pub fn fits_usize(width: u32, n: Tm) -> Tm {
    app(c(&super::kernel::fits_name(width, false), &[]), n)
}

/// The `usize` of `width` bits whose model is the number `n`, by the proof
/// that it fits (`Kernel.constArg`).
pub fn usize_snap(width: u32, n: Tm, fits: Tm) -> Tm {
    match int_parts(width, false) {
        Ok((domain, range)) => apps(
            c("PSigma.mk", &[1, 0]),
            [embed(&domain), embed(&range), n, fits],
        ),
        Err(e) => Tm::Unrepresented { what: e },
    }
}

/// The logical code of a float. All NaNs have one model, and all
/// other values retain their own bits (Kernel.floatModel).
pub fn float_model(width: u32, x: Tm) -> Tm {
    let inf = match width {
        32 => 0x7f80_0000_u128,
        64 => 0x7ff0_0000_0000_0000_u128,
        _ => {
            return Tm::Unrepresented {
                what: "the model of a float of this width".into(),
            };
        }
    };
    let bits = int_model_of(width, false, x.clone());
    let magnitude = apps(c("Nat.mod", &[]), [bits, nat(1 << (width - 1))]);
    let nan = apps(c("Nat.ble", &[]), [nat(inf + 1), magnitude]);
    let code = int_const(((1_u128 << width) - 1).into(), width, false);
    apps(
        c("Bool.rec", &[1]),
        [lam(c("Bool", &[]), int_ty(width, false)), x, code, nan],
    )
}

/// The model of an integer operand `x` (`ops.by.prop`): the value of its
/// snapshot, a `Nat` when unsigned and an `Int` when signed.
pub fn int_model(width: u32, signed: bool, x: &str) -> Tm {
    int_model_of(width, signed, Tm::Var { x: x.to_string() })
}

/// The model of an integer snapshot `t`: its value.
pub fn int_model_of(width: u32, signed: bool, t: Tm) -> Tm {
    match int_parts(width, signed) {
        Ok((domain, range)) => apps(c("PSigma.fst", &[1, 0]), [embed(&domain), embed(&range), t]),
        Err(e) => Tm::Unrepresented { what: e },
    }
}

/// [`super::kernel::covers`], of terms as trees.
pub fn covers(lo: &Tm, hi: &Tm, n: &Tm) -> bool {
    /// The function and its arguments.
    fn head(mut t: &Tm) -> (&Tm, Vec<&Tm>) {
        let mut args = vec![];
        while let Tm::App { f, a } = t {
            args.push(&**a);
            t = f;
        }
        args.reverse();
        (t, args)
    }
    fn is(t: &Tm, x: &str) -> bool {
        matches!(t, Tm::Const { name, .. } if &**name == x)
    }
    fn numeral(t: &Tm) -> &Tm {
        if let (fst, args) = head(t)
            && let [_, _, pair] = args[..]
            && is(fst, "PSigma.fst")
            && let (mk, args) = head(pair)
            && let [_, _, n, _] = args[..]
            && is(mk, "PSigma.mk")
        {
            return n;
        }
        t
    }
    *numeral(lo) == nat(0) && numeral(hi) == numeral(n)
}

/// The numeral `2^n`, for `n <= 128`.
pub fn pow2(n: u32) -> Tm {
    let n = match 1u128.checked_shl(n) {
        Some(v) => v.to_string(),
        None => "340282366920938463463374607431768211456".to_string(),
    };
    Tm::Nat { n }
}

pub fn nat(n: u128) -> Tm {
    Tm::Nat { n: n.to_string() }
}

/// `a = b` at `A`, a type in `Type`.
pub fn eq(a_ty: Tm, a: Tm, b: Tm) -> Tm {
    apps(c("Eq", &[1]), [a_ty, a, b])
}

/// `a < b` on `Nat`, which is `a + 1 <= b`.
pub fn nat_lt(a: Tm, b: Tm) -> Tm {
    apps(c("Nat.le", &[]), [app(c("Nat.succ", &[]), a), b])
}

pub fn nat_le(a: Tm, b: Tm) -> Tm {
    apps(c("Nat.le", &[]), [a, b])
}

pub fn nat_op(op: &str, a: Tm, b: Tm) -> Tm {
    apps(c(op, &[]), [a, b])
}

/// `!p`, which is `p -> False`.
pub fn not_prop(p: Tm) -> Tm {
    Tm::Pi {
        domain: Arc::new(p),
        body: Arc::new(c("False", &[])),
    }
}

pub fn and_prop(p: Tm, q: Tm) -> Tm {
    apps(c("And", &[]), [p, q])
}

pub fn or_prop(p: Tm, q: Tm) -> Tm {
    apps(c("Or", &[]), [p, q])
}

/// The `Int` numeral `n`.
pub fn int_lit(n: i128) -> Tm {
    if n >= 0 {
        app(c("Int.ofNat", &[]), nat(n as u128))
    } else {
        app(c("Int.negSucc", &[]), nat(n.unsigned_abs() - 1))
    }
}

/// `-2^(w - 1)` as an `Int` numeral, for `w <= 128`.
pub fn int_min(width: u32) -> Tm {
    // `Int.negSucc (2^(w-1) - 1)`
    let m = (1u128 << (width - 1)) - 1;
    app(c("Int.negSucc", &[]), nat(m))
}

/// `Int.ofNat n`, an `Int` from a `Nat` term.
pub fn int_of_nat(n: Tm) -> Tm {
    app(c("Int.ofNat", &[]), n)
}

/// `pow2 n`, the prelude's `2^n`, which shifts are stated with.
pub fn pow2_of(n: Tm) -> Tm {
    app(c("pow2", &[]), n)
}

/// `-2^(W-1) <= r && r < 2^(W-1)`: `r` fits the signed type of width `w`,
/// with the prelude's `Int.le` and `Int.lt` (`CoreSpec.Integers`).
pub(super) fn signed_between(min: Tm, r: Tm, limit: Tm) -> Tm {
    and_prop(
        apps(c("Int.le", &[]), [min, r.clone()]),
        apps(c("Int.lt", &[]), [r, limit]),
    )
}

pub fn pi(domain: Tm, body: Tm) -> Tm {
    Tm::Pi {
        domain: Arc::new(domain),
        body: Arc::new(body),
    }
}

/// The record shape of a tuple or a payload: its components named by
/// position (`Kernel.positional`).
pub fn positional(name: &str, shapes: Vec<super::ShapeTree>) -> super::ShapeTree {
    super::ShapeTree::Record {
        name: name.into(),
        fields: shapes
            .into_iter()
            .enumerate()
            .map(|(i, s)| (i.to_string(), s))
            .collect(),
    }
}

// Array and slice contents (RFC 0031), as [`super::kernel::list_ty`] ..
// make them in the store. An element type names the binders outside it
// here, by name and not by index, so it reads the same under these binders.

/// The elements of a list, an array or a slice, as
/// [`super::kernel::Elems`]: their snapshot type `E`, in `Sort level`.
#[derive(Clone, Debug)]
pub struct Elems {
    pub ty: Tm,
    pub level: Level,
}

impl Elems {
    /// Elements of a type in `Type`.
    pub fn ordinary(ty: Tm) -> Elems {
        let level = Level::Num(1);
        Elems { ty, level }
    }

    /// `name`, a function of the prelude's lists, at the elements' level.
    pub fn of(&self, name: &str) -> Tm {
        at_levels(name, vec![self.level.clone()])
    }

    /// `name`, `PSigma` or one of its parts, at a sequence's levels: its
    /// list's and that of a proposition.
    fn pair(&self, name: &str) -> Tm {
        at_levels(name, vec![self.level.clone(), Level::Num(0)])
    }
}

/// `List E`.
pub fn list_ty(e: Elems) -> Tm {
    app(e.of("List"), e.ty)
}

/// `len E xs`.
pub fn list_len(e: Elems, xs: Tm) -> Tm {
    apps(e.of("List.length"), [e.ty, xs])
}

/// What an array's snapshot proves of its list: `fun l => len E l = n`.
pub fn array_range(e: Elems, n: Tm) -> Tm {
    lam(
        list_ty(e.clone()),
        eq(c("Nat", &[]), list_len(e, bound(0)), n),
    )
}

/// The snapshot type of an array of `n` elements of snapshot type `E`.
pub fn array_ty(e: Elems, n: Tm) -> Tm {
    apps(e.pair("PSigma"), [list_ty(e.clone()), array_range(e, n)])
}

/// The snapshot of the array of the elements `xs`, of snapshot type `E`
/// (`Kernel.array`).
pub fn array_of(e: Elems, xs: Vec<Tm>) -> Tm {
    let n = nat(xs.len() as u128);
    let nil = app(e.of("List.Nil"), e.ty.clone());
    let list = xs.into_iter().rev().fold(nil, |rest, x| {
        apps(e.of("List.Cons"), [e.ty.clone(), x, rest])
    });
    let length = apps(c("Eq.refl", &[1]), [c("Nat", &[]), n.clone()]);
    array_mk(e, n, list, length)
}

/// The snapshot of `[x; n]` (`Kernel.repeated`).
pub fn array_repeated(e: Elems, n: Tm, x: Tm) -> Tm {
    let of = |f| apps(e.of(f), [e.ty.clone(), n.clone(), x.clone()]);
    let (list, length) = (of("List.replicate"), of("List.length_replicate"));
    array_mk(e, n, list, length)
}

fn array_mk(e: Elems, n: Tm, list: Tm, length: Tm) -> Tm {
    apps(
        e.pair("PSigma.mk"),
        [list_ty(e.clone()), array_range(e, n), list, length],
    )
}

/// The list of an array's snapshot `x`.
pub fn array_list(e: Elems, n: Tm, x: Tm) -> Tm {
    apps(
        e.pair("PSigma.fst"),
        [list_ty(e.clone()), array_range(e, n), x],
    )
}

/// The proof an array's snapshot `x` holds: its list has `n` elements.
pub fn array_length(e: Elems, n: Tm, x: Tm) -> Tm {
    apps(
        e.pair("PSigma.snd"),
        [list_ty(e.clone()), array_range(e, n), x],
    )
}

/// What a slice's snapshot proves of its list: its length fits `usize`
/// ([`super::kernel::slice_range`]).
pub fn slice_range(width: u32, e: Elems) -> Tm {
    let fits = c(&super::kernel::fits_name(width, false), &[]);
    lam(list_ty(e.clone()), app(fits, list_len(e, bound(0))))
}

/// Text retains the validator's result in addition to the bound on
/// its length. A plain byte slice does not owe this second proof.
pub fn text_valid(xs: Tm) -> Tm {
    apps(c("Bytes.remaining", &[]), [xs, nat(0)])
}

pub fn text_fits(width: u32, xs: Tm) -> Tm {
    let fits = c(&super::kernel::fits_name(width, false), &[]);
    app(fits, list_len(Elems::ordinary(int_ty(8, false)), xs))
}

pub fn text_range(width: u32) -> Tm {
    lam(
        list_ty(Elems::ordinary(int_ty(8, false))),
        and_prop(text_fits(width, bound(0)), text_valid(bound(0))),
    )
}

pub fn text_ty(width: u32) -> Tm {
    apps(
        c("PSigma", &[1, 0]),
        [
            list_ty(Elems::ordinary(int_ty(8, false))),
            text_range(width),
        ],
    )
}

pub fn text_list(width: u32, x: Tm) -> Tm {
    apps(
        c("PSigma.fst", &[1, 0]),
        [
            list_ty(Elems::ordinary(int_ty(8, false))),
            text_range(width),
            x,
        ],
    )
}

/// The snapshot type of a slice of elements of snapshot type `E`.
pub fn slice_ty(width: u32, e: Elems) -> Tm {
    apps(
        e.pair("PSigma"),
        [list_ty(e.clone()), slice_range(width, e)],
    )
}

/// The snapshot of the text `text` (`Kernel::const_`): its bytes, as many
/// as fit `usize`.
pub fn text_const(width: u32, text: &str) -> Tm {
    let e = Elems::ordinary(int_ty(8, false));
    let nil = app(c("List.Nil", &[]), e.ty.clone());
    let bytes = text.bytes().rev().fold(nil, |rest, b| {
        let byte = int_const(u128::from(b).into(), 8, false);
        apps(c("List.Cons", &[]), [e.ty.clone(), byte, rest])
    });
    let fits = embed(&numeral_le(text.len() as u128, u128::MAX >> (128 - width)));
    apps(
        e.pair("PSigma.mk"),
        [list_ty(e.clone()), slice_range(width, e), bytes, fits],
    )
}

/// The snapshot of the range `0..hi` covering the array with snapshot `x`
/// (`Kernel::range`): the array's list, whose length `n` fits `usize`, as
/// the snapshot `hi` of `n` does.
pub fn whole_range(width: u32, e: Elems, n: Tm, x: Tm, hi: Tm) -> Tm {
    let (domain, range) = match int_parts(width, false) {
        Ok(p) => p,
        Err(e) => return Tm::Unrepresented { what: e },
    };
    let snd = e.pair("PSigma.snd");
    let xs = array_list(e.clone(), n.clone(), x.clone());
    let len = list_len(e.clone(), xs.clone());
    let had = apps(
        snd,
        [list_ty(e.clone()), array_range(e.clone(), n.clone()), x],
    );
    let fits = apps(
        c("PSigma.snd", &[1, 0]),
        [embed(&domain), embed(&range), hi],
    );
    let le = apps(c("Nat.le_of_eq'", &[]), [len.clone(), n.clone(), had]);
    let h = apps(
        c("Nat.le_trans", &[]),
        [len, n, nat(u128::MAX >> (128 - width)), le, fits],
    );
    apps(
        e.pair("PSigma.mk"),
        [list_ty(e.clone()), slice_range(width, e), xs, h],
    )
}

/// The list of a slice's snapshot `x`: of a pair as written, its first
/// part.
pub fn slice_list(width: u32, e: Elems, x: Tm) -> Tm {
    if let Tm::App { f, .. } = &x
        && let Tm::App { f, a: xs } = &**f
        && let Tm::App { f, .. } = &**f
        && let Tm::App { f, .. } = &**f
        && matches!(&**f, Tm::Const { name, .. } if &**name == "PSigma.mk")
    {
        return (**xs).clone();
    }
    apps(
        e.pair("PSigma.fst"),
        [list_ty(e.clone()), slice_range(width, e), x],
    )
}

/// `f` applied to each element of `xs : List E`, a `List M`, by the list's
/// recursor. `E`, `M` and `f` are closed under the binders it adds.
pub fn list_map(e: Elems, m: Elems, f: Tm, xs: Tm) -> Tm {
    let (le, lm) = (list_ty(e.clone()), list_ty(m.clone()));
    let motive = lam(le.clone(), lm.clone());
    let nil = app(m.of("List.Nil"), m.ty.clone());
    let step = apps(m.of("List.Cons"), [m.ty, app(f, bound(2)), bound(0)]);
    let step = lam(e.ty.clone(), lam(le, lam(lm, step)));
    let rec = at_levels("List.rec", vec![e.level, m.level]);
    apps(rec, [e.ty, motive, nil, step, xs])
}

// The walks of a tree, as the store's walks are of an id ([`super::terms`]).

use super::ShapeTree as Shape;
use super::kernel::lookup;

/// What [`Tm::map`] does with a subterm.
pub enum Part {
    /// It becomes this term, or stays as it is.
    Is(Option<Tm>),
    /// Its own parts are mapped.
    Within,
}

/// The terms `ts`, each that many binders in, mapped by `f`: none where it
/// changes none of them.
fn parts<const N: usize>(
    ts: [(&Arc<Tm>, u32); N],
    f: &mut dyn FnMut(&Tm, u32) -> Part,
) -> Option<[Arc<Tm>; N]> {
    let new = ts.map(|(t, d)| t.mapped(d, f).map(Arc::new));
    if new.iter().all(Option::is_none) {
        return None;
    }
    let mut old = ts.iter();
    Some(new.map(|t| {
        let (old, _) = old.next().expect("as many terms as before");
        t.unwrap_or_else(|| Arc::clone(old))
    }))
}

/// The common two-child case. Reuse both arcs on an unchanged path
/// without building arrays of intermediate terms for every application.
#[inline]
fn pair(
    [(a, da), (b, db)]: [(&Arc<Tm>, u32); 2],
    f: &mut dyn FnMut(&Tm, u32) -> Part,
) -> Option<[Arc<Tm>; 2]> {
    match (a.mapped(da, f), b.mapped(db, f)) {
        (None, None) => None,
        (x, y) => Some([
            x.map_or_else(|| a.clone(), Arc::new),
            y.map_or_else(|| b.clone(), Arc::new),
        ]),
    }
}

/// What [`Tm::subst`] does with `t`.
fn replaced(t: &Tm, s: &[(String, Tm)]) -> Part {
    match t {
        Tm::Var { x } => Part::Is(lookup(s, x.as_str()).cloned()),
        _ => Part::Within,
    }
}

/// What [`Tm::bind_names`] does with `t`, `d` binders in.
fn named(t: &Tm, names: &[(String, u32)], d: u32) -> Part {
    match t {
        Tm::Var { x } => {
            let at = names.iter().find(|(y, _)| y == x);
            Part::Is(at.map(|(_, k)| bound(k + d)))
        }
        _ => Part::Within,
    }
}

/// [`parts`] of a list.
fn mapped_all(ts: &[Tm], d: u32, f: &mut dyn FnMut(&Tm, u32) -> Part) -> Option<Vec<Tm>> {
    let mut new: Option<Vec<Tm>> = None;
    for (i, t) in ts.iter().enumerate() {
        match (t.mapped(d, f), &mut new) {
            (Some(t), Some(new)) => new.push(t),
            (Some(t), None) => {
                let mut start = Vec::with_capacity(ts.len());
                start.extend_from_slice(&ts[..i]);
                start.push(t);
                new = Some(start);
            }
            (None, Some(new)) => new.push(t.clone()),
            (None, None) => {}
        }
    }
    new
}

impl Tm {
    /// `self`, `d` binders in, with each subterm for which `f` gives another
    /// replaced by that one. `f` takes a subterm and the number of binders
    /// around it, those of a record shape's earlier fields included. What
    /// `f` leaves is shared with `self`, not copied.
    pub fn map(&self, d: u32, f: &mut dyn FnMut(&Tm, u32) -> Part) -> Tm {
        self.mapped(d, f).unwrap_or_else(|| self.clone())
    }

    /// `self` with each subterm for which `f` gives another replaced by that
    /// one; none where `f` changes nothing.
    pub fn changed(&self, f: &mut dyn FnMut(&Tm) -> Part) -> Option<Tm> {
        self.mapped(0, &mut |t, _| f(t))
    }

    /// [`Self::map`], where it changes anything.
    fn mapped(&self, d: u32, f: &mut dyn FnMut(&Tm, u32) -> Part) -> Option<Tm> {
        if let Part::Is(t) = f(self, d) {
            return t;
        }
        match self {
            Tm::App { f: g, a } => {
                let [g, a] = pair([(g, d), (a, d)], f)?;
                Some(Tm::App { f: g, a })
            }
            Tm::Lam { domain, body } => {
                let [domain, body] = pair([(domain, d), (body, d + 1)], f)?;
                Some(Tm::Lam { domain, body })
            }
            Tm::Pi { domain, body } => {
                let [domain, body] = pair([(domain, d), (body, d + 1)], f)?;
                Some(Tm::Pi { domain, body })
            }
            Tm::LetE { ty, value, body } => {
                let [ty, value, body] = parts([(ty, d), (value, d), (body, d + 1)], f)?;
                Some(Tm::LetE { ty, value, body })
            }
            Tm::Field { t, f: field } => {
                let [t] = parts([(t, d)], f)?;
                let f = field.clone();
                Some(Tm::Field { t, f })
            }
            Tm::SetField { t, f: field, v } => {
                let [t, v] = pair([(t, d), (v, d)], f)?;
                let f = field.clone();
                Some(Tm::SetField { t, f, v })
            }
            Tm::Record { s, values } => {
                let (shape, new) = (s.mapped(d, f), mapped_all(values, d, f));
                (shape.is_some() || new.is_some()).then(|| Tm::Record {
                    s: shape.map_or_else(|| s.clone(), Arc::new),
                    values: new.unwrap_or_else(|| values.clone()),
                })
            }
            Tm::Variant { s, v, values } => {
                let (shape, new) = (s.mapped(d, f), mapped_all(values, d, f));
                (shape.is_some() || new.is_some()).then(|| Tm::Variant {
                    s: shape.map_or_else(|| s.clone(), Arc::new),
                    v: v.clone(),
                    values: new.unwrap_or_else(|| values.clone()),
                })
            }
            Tm::IsBool { t, value } => {
                let [t] = parts([(t, d)], f)?;
                Some(Tm::IsBool { t, value: *value })
            }
            Tm::ShapeTy { s } => Some(Tm::ShapeTy {
                s: Arc::new(s.mapped(d, f)?),
            }),
            Tm::Cases { s, t, r, u, arms } => {
                let shape = s.mapped(d, f);
                let scrutinee = pair([(t, d), (r, d)], f);
                let new = mapped_all(arms, d, f);
                // its level is a sort among its parts, as in the store
                let level = match f(&Tm::Sort { u: u.clone() }, d) {
                    Part::Is(Some(Tm::Sort { u })) => Some(u),
                    _ => None,
                };
                if shape.is_none() && scrutinee.is_none() && new.is_none() && level.is_none() {
                    return None;
                }
                let [t, r] = scrutinee.unwrap_or_else(|| [t.clone(), r.clone()]);
                Some(Tm::Cases {
                    s: shape.map_or_else(|| s.clone(), Arc::new),
                    t,
                    r,
                    u: level.unwrap_or_else(|| u.clone()),
                    arms: new.unwrap_or_else(|| arms.clone()),
                })
            }
            Tm::Model { t, r } => {
                let [t, r] = pair([(t, d), (r, d)], f)?;
                Some(Tm::Model { t, r })
            }
            Tm::Var { .. }
            | Tm::Bound { .. }
            | Tm::Sort { .. }
            | Tm::Const { .. }
            | Tm::Nat { .. }
            | Tm::Unrepresented { .. }
            | Tm::Hole { .. }
            | Tm::Now { .. } => None,
        }
    }

    /// Replace variables by terms; binders are indices, so nothing is captured.
    pub fn subst(&self, s: &[(String, Tm)]) -> Tm {
        self.map(0, &mut |t, _| replaced(t, s))
    }

    /// `self`, `d` binders in, with each variable `names` lists replaced by
    /// the bound variable that many binders out (`terms::bind_names`).
    pub fn bind_names(&self, names: &[(String, u32)], d: u32) -> Tm {
        self.map(d, &mut |t, d| named(t, names, d))
    }

    pub fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            Tm::Var { x } => p(x),
            Tm::App { f, a } => f.any_var(p) || a.any_var(p),
            Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                domain.any_var(p) || body.any_var(p)
            }
            Tm::LetE { ty, value, body } => ty.any_var(p) || value.any_var(p) || body.any_var(p),
            Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.any_var(p),
            Tm::SetField { t, v, .. } => t.any_var(p) || v.any_var(p),
            Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                s.any_var(p) || values.iter().any(|v| v.any_var(p))
            }
            Tm::ShapeTy { s } => s.any_var(p),
            Tm::Cases { s, t, r, arms, .. } => {
                s.any_var(p) || t.any_var(p) || r.any_var(p) || arms.iter().any(|a| a.any_var(p))
            }
            Tm::Model { t, r } => t.any_var(p) || r.any_var(p),
            _ => false,
        }
    }

    /// The names of the constants the term uses.
    pub fn constants(&self) -> BTreeSet<&str> {
        let mut names = BTreeSet::new();
        self.any_const(&mut |name| {
            names.insert(name);
            false
        });
        names
    }

    /// The hole that `self` is, alone or applied to its request: what the
    /// search is asked to find a proof with (`logic.prove.strategy`).
    pub fn hole(&self) -> Option<u32> {
        match self {
            Tm::Hole { id } => Some(*id),
            Tm::App { f, .. } => f.hole(),
            _ => None,
        }
    }

    /// Whether `found` holds of a constant the term names, at any depth,
    /// the types its shapes are made of included. A snapshot type is named
    /// by its struct, enum or union. Stops at the first.
    pub fn any_const<'t>(&'t self, found: &mut dyn FnMut(&'t str) -> bool) -> bool {
        match self {
            Tm::Const { name, .. } => found(name),
            Tm::App { f, a } => f.any_const(found) || a.any_const(found),
            Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                domain.any_const(found) || body.any_const(found)
            }
            Tm::LetE { ty, value, body } => {
                ty.any_const(found) || value.any_const(found) || body.any_const(found)
            }
            Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.any_const(found),
            Tm::SetField { t, v, .. } => t.any_const(found) || v.any_const(found),
            Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                s.any_const(found) || values.iter().any(|v| v.any_const(found))
            }
            Tm::ShapeTy { s } => s.any_const(found),
            Tm::Cases { s, t, r, arms, .. } => {
                s.any_const(found)
                    || t.any_const(found)
                    || r.any_const(found)
                    || arms.iter().any(|a| a.any_const(found))
            }
            Tm::Model { t, r } => t.any_const(found) || r.any_const(found),
            Tm::Var { .. }
            | Tm::Bound { .. }
            | Tm::Sort { .. }
            | Tm::Nat { .. }
            | Tm::Unrepresented { .. }
            | Tm::Hole { .. }
            | Tm::Now { .. } => false,
        }
    }

    /// Replace each `hole i` and `now i x` whose `i` has an entry in `fs`
    /// (`elab.hole`). A hole goes with its request ([`Self::hole`]).
    pub fn fill(&self, fs: &[(u32, Tm)]) -> Tm {
        self.put(&|_, id| fs.iter().find(|e| e.0 == id).map(|e| e.1.clone()))
    }

    /// Give each `hole i` and `now i x` whose `i` has an entry in `ids`
    /// the number there. A hole keeps its request, whose own holes are
    /// numbered again too.
    pub fn renumber(&self, ids: &[(u32, u32)]) -> Tm {
        fn at(t: &Tm, id: u32, ids: &[(u32, u32)]) -> Tm {
            match t {
                Tm::App { f, a } => Tm::App {
                    f: Arc::new(at(f, id, ids)),
                    a: Arc::new(a.renumber(ids)),
                },
                Tm::Now { x, .. } => Tm::Now { id, x: x.clone() },
                _ => Tm::Hole { id },
            }
        }
        self.put(&|t, id| {
            let (_, new) = ids.iter().find(|e| e.0 == id)?;
            Some(at(t, *new, ids))
        })
    }

    /// What `f` gives for each hole, with its request, and each current
    /// value, by id. `None` leaves it, and looks through its request.
    fn put(&self, f: &dyn Fn(&Tm, u32) -> Option<Tm>) -> Tm {
        self.map(0, &mut |t, _| match t {
            Tm::Hole { id } | Tm::Now { id, .. } => Part::Is(f(t, *id)),
            Tm::App { .. } if let Some(u) = t.hole().and_then(|id| f(t, id)) => Part::Is(Some(u)),
            _ => Part::Within,
        })
    }

    /// The holes (`None`) and current values (`Some(x)`) of the term, by
    /// id, in order. A hole in the request of another is the search's to
    /// fill, and is not listed ([`Self::hole`]).
    pub fn holes(&self) -> Vec<(u32, Option<String>)> {
        let mut out = vec![];
        self.holes_into(&mut out);
        out
    }

    fn holes_into(&self, out: &mut Vec<(u32, Option<String>)>) {
        match self {
            Tm::Hole { id } => out.push((*id, None)),
            Tm::Now { id, x } => out.push((*id, Some(x.clone()))),
            Tm::App { f, a } if self.hole().is_some() => {
                f.holes_into(out);
                let request = a.holes().into_iter();
                out.extend(request.filter(|(_, x)| x.is_some()));
            }
            Tm::App { f, a } => {
                f.holes_into(out);
                a.holes_into(out);
            }
            Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                domain.holes_into(out);
                body.holes_into(out);
            }
            Tm::LetE { ty, value, body } => {
                ty.holes_into(out);
                value.holes_into(out);
                body.holes_into(out);
            }
            Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.holes_into(out),
            Tm::SetField { t, v, .. } => {
                t.holes_into(out);
                v.holes_into(out);
            }
            Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                s.holes_into(out);
                values.iter().for_each(|v| v.holes_into(out));
            }
            Tm::ShapeTy { s } => s.holes_into(out),
            Tm::Cases { s, t, r, arms, .. } => {
                s.holes_into(out);
                t.holes_into(out);
                r.holes_into(out);
                arms.iter().for_each(|a| a.holes_into(out));
            }
            Tm::Model { t, r } => {
                t.holes_into(out);
                r.holes_into(out);
            }
            _ => {}
        }
    }
}

impl Shape {
    /// [`Tm::any_const`] of the types and propositions the shape is made
    /// of, and of the structs, enums and unions whose snapshot types it
    /// names. The names of its fields are not constants.
    pub fn any_const<'t>(&'t self, found: &mut dyn FnMut(&'t str) -> bool) -> bool {
        match self {
            Shape::Scalar { r#type } | Shape::Proof { prop: r#type } => r#type.any_const(found),
            Shape::Record { fields, .. } => fields.iter().any(|(_, x)| x.any_const(found)),
            Shape::Named { name, args } => found(name) || args.iter().any(|a| a.any_const(found)),
        }
    }

    /// [`Tm::mapped`] of the types and propositions the shape is made of. A
    /// record's field is under a binder for each field before it.
    fn mapped(&self, d: u32, f: &mut dyn FnMut(&Tm, u32) -> Part) -> Option<Shape> {
        match self {
            Shape::Scalar { r#type } => {
                let [r#type] = parts([(r#type, d)], f)?;
                Some(Shape::Scalar { r#type })
            }
            Shape::Proof { prop } => {
                let [prop] = parts([(prop, d)], f)?;
                Some(Shape::Proof { prop })
            }
            Shape::Record { name, fields } => {
                let new: Vec<_> = (d..)
                    .zip(fields)
                    .map(|(d, (_, s))| s.mapped(d, f))
                    .collect();
                new.iter().any(Option::is_some).then(|| Shape::Record {
                    name: name.clone(),
                    fields: fields
                        .iter()
                        .zip(new)
                        .map(|((x, s), new)| (x.clone(), new.unwrap_or_else(|| s.clone())))
                        .collect(),
                })
            }
            Shape::Named { name, args } => Some(Shape::Named {
                name: name.clone(),
                args: mapped_all(args, d, f)?,
            }),
        }
    }

    fn holes_into(&self, out: &mut Vec<(u32, Option<String>)>) {
        match self {
            Shape::Scalar { r#type } | Shape::Proof { prop: r#type } => r#type.holes_into(out),
            Shape::Record { fields, .. } => fields.iter().for_each(|(_, x)| x.holes_into(out)),
            Shape::Named { args, .. } => args.iter().for_each(|a| a.holes_into(out)),
        }
    }
}

impl Shape {
    /// [`Tm::subst`] in a shape.
    pub fn subst(&self, s: &[(String, Tm)]) -> Shape {
        self.mapped(0, &mut |t, _| replaced(t, s))
            .unwrap_or_else(|| self.clone())
    }

    /// [`Tm::bind_names`] in a shape.
    pub fn bind_names(&self, names: &[(String, u32)], d: u32) -> Shape {
        self.mapped(d, &mut |t, d| named(t, names, d))
            .unwrap_or_else(|| self.clone())
    }

    pub fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            Shape::Scalar { r#type } | Shape::Proof { prop: r#type } => r#type.any_var(p),
            Shape::Record { fields, .. } => fields.iter().any(|(_, x)| x.any_var(p)),
            Shape::Named { args, .. } => args.iter().any(|a| a.any_var(p)),
        }
    }
}

/// The tree of the term `t` of the store `st`.
pub fn tree(st: &Store, t: TmId) -> Tm {
    super::terms::unfold(st, t)
}

/// The shape tree `s` in the store.
pub fn shape_id(st: &mut Store, s: &Shape) -> super::terms::ShapeId {
    super::terms::intern_shape(st, s).expect("a built shape fits the store")
}

/// The tree of the shape `s` of the store `st`.
pub fn shape_tree(st: &Store, s: super::terms::ShapeId) -> Shape {
    super::terms::unfold_shape(st, s)
}

/// The kernel term of the tree `t` under the named binders `names`
/// ([`super::kernel::lower_under`]), for a tree built outside a program's
/// store: it is put in a store of its own for the lowering.
pub fn lower_under(names: &[String], t: &Tm) -> Result<Term, String> {
    let mut st = Store::new();
    let t = intern(&mut st, t)?;
    super::kernel::lower_under(&mut st, names, t)
}

/// The kernel term of the closed tree `t`, as [`lower_under`] reads it.
pub fn lower_closed(t: &Tm) -> Result<SharedTerm, String> {
    let mut st = Store::new();
    let t = intern(&mut st, t)?;
    super::kernel::lower_closed(&mut st, t)
}

/// [`lower_under`] in a program that declares `types`
/// ([`super::kernel::lower_closed_at`]), whose ids are `st`'s.
pub fn lower_under_at(
    st: &mut Store,
    types: super::lower::TypeDecls<'_>,
    names: &[String],
    t: &Tm,
) -> Result<Term, String> {
    let t = intern(st, t)?;
    super::kernel::lower_under_at(st, types, names, t)
}

/// [`lower_closed`] in a program that declares `types`
/// ([`super::kernel::lower_closed_at`]), whose ids are `st`'s.
pub fn lower_closed_at(
    st: &mut Store,
    types: super::lower::TypeDecls<'_>,
    t: &Tm,
) -> Result<SharedTerm, String> {
    let t = intern(st, t)?;
    super::kernel::lower_closed_at(st, types, t)
}
