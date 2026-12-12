//! Terms built as trees: the notation for the fixed formulas the checker
//! states (integer snapshots, primitive results and bounds). A formula is
//! built whole and then put in the store once ([`id`]); code that reads or
//! rewrites terms works on store ids ([`super::terms`]).

use super::TmTree as Tm;
use super::kernel::{int_parts, kapps, kc, knat, numeral_le};
use super::terms::{TmId, intern};
use crate::proof_kernel::Term;
use super::Integer;
use proverb_store::terms::Store;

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
        domain: Box::new(domain),
        body: Box::new(body),
    }
}

pub fn c(name: &str, levels: &[u32]) -> Tm {
    Tm::Const {
        name: name.to_string(),
        levels: levels.to_vec(),
    }
}

pub fn app(f: Tm, a: Tm) -> Tm {
    Tm::App {
        f: Box::new(f),
        a: Box::new(a),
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
        Term::Sort { level } => Tm::Sort { u: *level },
        Term::Bound { index } => Tm::Bound { i: *index },
        Term::Constant { name, levels } => c(name, levels),
        Term::App { r#fn, arg } => app(embed(r#fn), embed(arg)),
        Term::Lam { domain, body } => Tm::Lam {
            domain: Box::new(embed(domain)),
            body: Box::new(embed(body)),
        },
        Term::Pi { domain, body } => Tm::Pi {
            domain: Box::new(embed(domain)),
            body: Box::new(embed(body)),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Tm::LetE {
            ty: Box::new(embed(r#type)),
            value: Box::new(embed(value)),
            body: Box::new(embed(body)),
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
        domain: Box::new(p),
        body: Box::new(c("False", &[])),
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

/// `pow 2 n`, with `pow` the power the program names (`Lang.pow`).
pub fn pow2_of(pow: &str, n: Tm) -> Tm {
    apps(c(pow, &[]), [nat(2), n])
}

/// `-2^(W-1) <= r && r < 2^(W-1)`: `r` fits the signed type of width `w`,
/// with the prelude's `Int.le` and `Int.lt` (`CoreSpec.Integers`).
pub fn signed_fits(width: u32, r: Tm) -> Tm {
    and_prop(
        apps(c("Int.le", &[]), [int_min(width), r.clone()]),
        apps(c("Int.lt", &[]), [r, int_of_nat(pow2(width - 1))]),
    )
}


pub fn pi(domain: Tm, body: Tm) -> Tm {
    Tm::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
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
