//! Integer operators on known values (`const.eval`): the number that the
//! program would compute, or why it would stop there.

use crate::codes;
use crate::ty::IntTy;
use proverb_syntax::{Diagnostic, Span};
use proverb_target::Target;

/// Why an operator gives no number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    LessThanZero,
    OutOfRange,
    DivisionByZero,
    /// `T::MIN % -1`, whose quotient does not fit (`ops.int.div`)
    LeastByMinusOne,
    /// A `u128` past `i128::MAX`, which values here cannot hold.
    Unheld,
}

type R = Result<i128, Stop>;

/// `v` if it is a value of `ty`.
pub(crate) fn fit(ty: IntTy, target: Target, v: Option<i128>) -> R {
    match v {
        Some(v) if v < 0 && !ty.signed() => Err(Stop::LessThanZero),
        Some(v) if v < ty.min(target) || (v >= 0 && v as u128 > ty.max(target)) => {
            Err(Stop::OutOfRange)
        }
        Some(v) => Ok(v),
        None if ty == IntTy::U128 => Err(Stop::Unheld),
        None => Err(Stop::OutOfRange),
    }
}

/// `a op b` for two values of `ty`, or for a value of `ty` and a shift's
/// count. `None` if `op` gives no integer.
pub(crate) fn binary(op: &str, ty: IntTy, target: Target, a: i128, b: i128) -> Option<R> {
    let fit = |v| fit(ty, target, v);
    Some(match op {
        "+" => fit(a.checked_add(b)),
        "-" => fit(a.checked_sub(b)),
        "*" => fit(a.checked_mul(b)),
        "/" | "%" if b == 0 => Err(Stop::DivisionByZero),
        "/" => fit(a.checked_div(b)),
        "%" if b == -1 && a == ty.min(target) => Err(Stop::LeastByMinusOne),
        "%" => Ok(a % b),
        // `a << b` is `a * 2^b`, and `a >> b` is `floor(a / 2^b)`, for any
        // count (`ops.int.bits`), whose type has no negative values
        "<<" | ">>" if b < 0 => return None,
        "<<" if a == 0 => Ok(0),
        "<<" if b >= i128::from(ty.bits(target)) => Err(Stop::OutOfRange),
        "<<" => fit(Some(a << b).filter(|v| v >> b == a)),
        ">>" => Ok(a >> b.min(127)),
        "&" => Ok(a & b),
        "|" => Ok(a | b),
        "^" => Ok(a ^ b),
        _ => return None,
    })
}

/// `-a` (`ops.int.neg`).
pub(crate) fn negate(ty: IntTy, target: Target, a: i128) -> R {
    fit(ty, target, a.checked_neg())
}

/// `!a`, which flips each bit of the type (`ops.int.bits`).
pub(crate) fn complement(ty: IntTy, target: Target, a: i128) -> R {
    if ty.signed() {
        return Ok(!a);
    }
    i128::try_from(ty.max(target) ^ a as u128).map_err(|_| Stop::Unheld)
}

/// The error for the number `written`, which is no value of `ty`.
pub(crate) fn no_value(
    written: &str,
    at: Span,
    ty: IntTy,
    target: Target,
    why: Stop,
) -> Diagnostic {
    let name = ty.name();
    ranged(
        format!("`{written}` is not a value of `{name}`"),
        at,
        ty,
        target,
        why,
    )
}

/// The error for the operation at `at`, which has no result. `operation` is
/// written with the values that it works on.
pub(crate) fn no_result(
    operation: &str,
    at: Span,
    ty: IntTy,
    target: Target,
    why: Stop,
) -> Diagnostic {
    if why == Stop::DivisionByZero {
        return Diagnostic::new(
            codes::LITERAL_RANGE,
            format!("`{operation}` divides by 0"),
            at,
            "this has no result",
        );
    }
    let name = ty.name();
    ranged(
        format!("`{operation}` overflows `{name}`"),
        at,
        ty,
        target,
        why,
    )
}

fn ranged(title: String, at: Span, ty: IntTy, target: Target, why: Stop) -> Diagnostic {
    let name = ty.name();
    let why = match why {
        Stop::LessThanZero => "less than 0".to_string(),
        Stop::OutOfRange | Stop::Unheld => format!("out of the range of `{name}`"),
        Stop::DivisionByZero => "a division by 0".to_string(),
        Stop::LeastByMinusOne => format!("the least `{name}` divided by -1"),
    };
    Diagnostic::new(codes::LITERAL_RANGE, title, at, why).note(format!(
        "the values of `{name}` are {} to {}",
        ty.min(target),
        ty.max(target)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(ty: IntTy) -> std::ops::RangeInclusive<i128> {
        let t = Target::default();
        ty.min(t)..=ty.max(t) as i128
    }

    /// Every operator on every pair of `i8` and of `u8`, against Rust's.
    #[test]
    fn agrees_with_rust_on_every_pair_of_bytes() {
        let t = Target::default();
        fn same(op: &str, a: i128, b: i128, got: Option<R>, want: Option<i128>) {
            assert_eq!(got.expect(op).ok(), want, "{a} {op} {b}");
        }
        for a in all(IntTy::I8) {
            for b in all(IntTy::I8) {
                let (x, y) = (a as i8, b as i8);
                let go = |op| binary(op, IntTy::I8, t, a, b);
                let wide = |v: Option<i8>| v.map(i128::from);
                same("+", a, b, go("+"), wide(x.checked_add(y)));
                same("-", a, b, go("-"), wide(x.checked_sub(y)));
                same("*", a, b, go("*"), wide(x.checked_mul(y)));
                same("/", a, b, go("/"), wide(x.checked_div(y)));
                same("%", a, b, go("%"), wide(x.checked_rem(y)));
                same("&", a, b, go("&"), Some(i128::from(x & y)));
                same("|", a, b, go("|"), Some(i128::from(x | y)));
                same("^", a, b, go("^"), Some(i128::from(x ^ y)));
            }
            assert_eq!(complement(IntTy::I8, t, a), Ok(i128::from(!(a as i8))));
            assert_eq!(
                negate(IntTy::I8, t, a).ok(),
                (a as i8).checked_neg().map(i128::from)
            );
        }
        for a in all(IntTy::U8) {
            for b in all(IntTy::U8) {
                let (x, y) = (a as u8, b as u8);
                let go = |op| binary(op, IntTy::U8, t, a, b);
                let wide = |v: Option<u8>| v.map(i128::from);
                same("+", a, b, go("+"), wide(x.checked_add(y)));
                same("-", a, b, go("-"), wide(x.checked_sub(y)));
                same("*", a, b, go("*"), wide(x.checked_mul(y)));
                same("/", a, b, go("/"), wide(x.checked_div(y)));
                same("%", a, b, go("%"), wide(x.checked_rem(y)));
                same("^", a, b, go("^"), Some(i128::from(x ^ y)));
            }
            assert_eq!(complement(IntTy::U8, t, a), Ok(i128::from(!(a as u8))));
        }
    }

    /// A shift is a product or a floored quotient by a power of 2, for a
    /// count past the width too, which is where it differs from Rust's.
    #[test]
    fn shifts_have_their_mathematical_meaning() {
        let t = Target::default();
        for ty in [IntTy::I8, IntTy::U8] {
            for a in all(ty) {
                for n in 0..=20 {
                    let left = a * (1 << n);
                    let fits = all(ty).contains(&left);
                    let got = binary("<<", ty, t, a, n).unwrap().ok();
                    assert_eq!(got, fits.then_some(left), "{a} << {n}");
                    let right = binary(">>", ty, t, a, n).unwrap();
                    assert_eq!(right, Ok(a.div_euclid(1 << n)), "{a} >> {n}");
                }
            }
        }
        assert_eq!(binary(">>", IntTy::I8, t, -3, 1000), Some(Ok(-1)));
        assert_eq!(binary("<<", IntTy::I8, t, 0, 1000), Some(Ok(0)));
        assert_eq!(binary("<<", IntTy::I8, t, 1, -1), None);
        assert_eq!(binary(">>", IntTy::I8, t, 1, -1), None);
    }

    #[test]
    fn a_large_u128_is_not_called_an_error() {
        let t = Target::default();
        let big = i128::MAX;
        assert_eq!(binary("+", IntTy::U128, t, big, 1), Some(Err(Stop::Unheld)));
        assert_eq!(
            binary("<<", IntTy::U128, t, 1, 127),
            Some(Err(Stop::Unheld))
        );
        assert_eq!(complement(IntTy::U128, t, 0), Err(Stop::Unheld));
        assert_eq!(
            binary("+", IntTy::I128, t, big, 1),
            Some(Err(Stop::OutOfRange))
        );
    }
}
