//! The primitive operations on integers, as `lean/Proverb/CoreSpec/Prim.lean`
//! gives them.
//!
//! An integer is held as 128 bits in the form of its type: an unsigned
//! value as itself, a signed value extended by its sign. An operation is
//! done on those bits by the machine operation of that width, and the
//! question whether the exact result is a value of the type is answered
//! beside it.

use proverb_erase::{CountOp, Op, Overflow};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Out {
    Int(u128),
    Bool(bool),
    Abort,
    /// Undefined behaviour: Core proved it does not happen.
    Undefined(&'static str),
}

/// The bits of a value of the type that is congruent to `raw` modulo
/// `2^bits`.
pub fn form(bits: u32, signed: bool, raw: u128) -> u128 {
    if bits >= 128 {
        return raw;
    }
    let mask = (1u128 << bits) - 1;
    let low = raw & mask;
    if signed && low >> (bits - 1) == 1 {
        low | !mask
    } else {
        low
    }
}

fn fits_signed(bits: u32, v: i128) -> bool {
    bits >= 128 || (-(1i128 << (bits - 1)) <= v && v < 1i128 << (bits - 1))
}

fn fits_unsigned(bits: u32, v: u128) -> bool {
    bits >= 128 || v < 1u128 << bits
}

/// The exact result met by the mode: `fits` says whether it is a value of
/// the type, and `wrapped` is the value of the type congruent to it.
fn by_mode(mode: Overflow, fits: bool, wrapped: u128) -> Out {
    match mode {
        Overflow::Flag => Out::Bool(!fits),
        _ if fits => Out::Int(wrapped),
        Overflow::Checked => Out::Abort,
        Overflow::Wrapping => Out::Int(wrapped),
        Overflow::Proved => Out::Undefined("a proved operation whose result does not fit"),
    }
}

/// An arithmetic, bitwise or shift operation on integers. A shift count has its own signedness.
pub fn arith(
    op: Op,
    mode: Overflow,
    bits: u32,
    signed: bool,
    a: u128,
    b: u128,
    rhs_signed: bool,
) -> Out {
    let wrapped = |raw: u128| form(bits, signed, raw);
    // The exact result of an operation on the 128-bit forms, when 128 bits
    // hold it, and the result modulo `2^128`.
    let exact = |s: Option<i128>, u: Option<u128>, raw: u128| {
        let fits = if signed {
            s.is_some_and(|v| fits_signed(bits, v))
        } else {
            u.is_some_and(|v| fits_unsigned(bits, v))
        };
        by_mode(mode, fits, wrapped(raw))
    };
    let (sa, sb) = (a as i128, b as i128);
    match op {
        Op::Add => exact(sa.checked_add(sb), a.checked_add(b), a.wrapping_add(b)),
        Op::Sub => exact(sa.checked_sub(sb), a.checked_sub(b), a.wrapping_sub(b)),
        Op::Mul => exact(sa.checked_mul(sb), a.checked_mul(b), a.wrapping_mul(b)),
        Op::Div | Op::Mod => {
            if b == 0 {
                return if mode == Overflow::Proved {
                    Out::Undefined("a proved division by zero")
                } else {
                    Out::Abort
                };
            }
            if op == Op::Div {
                let raw = if signed {
                    sa.wrapping_div(sb) as u128
                } else {
                    a / b
                };
                exact(sa.checked_div(sb), Some(a / b), raw)
            } else {
                // A remainder is always a value of the type.
                let raw = if signed {
                    sa.wrapping_rem(sb) as u128
                } else {
                    a % b
                };
                by_mode(mode, true, wrapped(raw))
            }
        }
        Op::BitAnd => Out::Int(wrapped(a & b)),
        Op::BitOr => Out::Int(wrapped(a | b)),
        Op::BitXor => Out::Int(wrapped(a ^ b)),
        Op::Shl | Op::Shr => {
            if rhs_signed && sb < 0 {
                return if mode == Overflow::Proved {
                    Out::Undefined("a proved shift by a negative count")
                } else {
                    Out::Abort
                };
            }
            if op == Op::Shr {
                // The floor of `a / 2^b`.
                return Out::Int(if signed {
                    (sa >> b.min(127)) as u128
                } else if b >= 128 {
                    0
                } else {
                    a >> b
                });
            }
            // `a * 2^b`.
            let raw = if b >= 128 { 0 } else { a << b };
            let fits = if a == 0 {
                true
            } else if signed {
                if b >= 127 {
                    // `-1 * 2^127` is the least 128-bit value.
                    b == 127 && sa == -1 && bits >= 128
                } else {
                    sa.checked_mul(1i128 << b)
                        .is_some_and(|v| fits_signed(bits, v))
                }
            } else {
                b < 128 && (a << b) >> b == a && fits_unsigned(bits, a << b)
            };
            by_mode(mode, fits, wrapped(raw))
        }
        Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => Out::Bool(compare(op, signed, a, b)),
    }
}

/// A comparison of two values of one type in their forms.
pub fn compare(op: Op, signed: bool, a: u128, b: u128) -> bool {
    let order = if signed {
        (a as i128).cmp(&(b as i128))
    } else {
        a.cmp(&b)
    };
    match op {
        Op::Eq => order.is_eq(),
        Op::Ne => order.is_ne(),
        Op::Lt => order.is_lt(),
        Op::Le => order.is_le(),
        Op::Gt => order.is_gt(),
        Op::Ge => order.is_ge(),
        _ => unreachable!("compare is called for comparisons"),
    }
}

/// The complement of an integer's bits.
pub fn not(bits: u32, signed: bool, a: u128) -> u128 {
    form(bits, signed, !a)
}

pub fn neg(mode: Overflow, bits: u32, signed: bool, a: u128) -> Out {
    let fits = if signed {
        (a as i128)
            .checked_neg()
            .is_some_and(|v| fits_signed(bits, v))
    } else {
        a == 0
    };
    by_mode(mode, fits, form(bits, signed, a.wrapping_neg()))
}

/// A value of an integer type as a value of another: the same number.
pub fn convert(mode: Overflow, from_signed: bool, a: u128, bits: u32, signed: bool) -> Out {
    let fits = match (from_signed, signed) {
        (true, true) => fits_signed(bits, a as i128),
        (true, false) => (a as i128) >= 0 && fits_unsigned(bits, a),
        (false, false) => fits_unsigned(bits, a),
        (false, true) => a < 1u128 << (bits.min(128) - 1),
    };
    by_mode(mode, fits, form(bits, signed, a))
}

/// A count of the bits of an integer at a width.
pub fn count(op: CountOp, bits: u32, a: u128) -> u32 {
    let u = if bits >= 128 {
        a
    } else {
        a & ((1u128 << bits) - 1)
    };
    match op {
        CountOp::Ones => u.count_ones(),
        CountOp::LeadingZeros => u.leading_zeros() - (128 - bits),
        CountOp::TrailingZeros => u.trailing_zeros().min(bits),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Overflow::*;

    fn arith(op: Op, mode: Overflow, bits: u32, signed: bool, a: u128, b: u128) -> Out {
        super::arith(op, mode, bits, signed, a, b, signed)
    }

    fn int(v: i128) -> u128 {
        v as u128
    }

    #[test]
    fn a_result_outside_the_type_is_met_by_the_mode() {
        assert_eq!(arith(Op::Add, Checked, 8, false, 200, 100), Out::Abort);
        assert_eq!(arith(Op::Add, Wrapping, 8, false, 200, 100), Out::Int(44));
        assert_eq!(arith(Op::Add, Flag, 8, false, 200, 100), Out::Bool(true));
        assert_eq!(arith(Op::Add, Flag, 8, false, 100, 100), Out::Bool(false));
        assert_eq!(arith(Op::Sub, Checked, 32, false, 1, 2), Out::Abort);
        assert_eq!(
            arith(Op::Sub, Wrapping, 32, false, 1, 2),
            Out::Int(u128::from(u32::MAX))
        );
        assert_eq!(
            arith(Op::Add, Wrapping, 8, true, int(127), int(1)),
            Out::Int(int(-128))
        );
        assert_eq!(
            arith(Op::Mul, Checked, 128, false, u128::MAX, 2),
            Out::Abort
        );
        assert_eq!(
            arith(Op::Mul, Wrapping, 128, true, int(i128::MIN), int(-1)),
            Out::Int(int(i128::MIN))
        );
    }

    #[test]
    fn division_truncates_and_the_least_value_over_minus_one_does_not_fit() {
        assert_eq!(
            arith(Op::Div, Checked, 32, true, int(-7), int(2)),
            Out::Int(int(-3))
        );
        assert_eq!(
            arith(Op::Mod, Checked, 32, true, int(-7), int(2)),
            Out::Int(int(-1))
        );
        assert_eq!(
            arith(Op::Div, Checked, 8, true, int(-128), int(-1)),
            Out::Abort
        );
        assert_eq!(
            arith(Op::Div, Wrapping, 8, true, int(-128), int(-1)),
            Out::Int(int(-128))
        );
        assert_eq!(
            arith(Op::Mod, Checked, 128, true, int(i128::MIN), int(-1)),
            Out::Int(0)
        );
        assert_eq!(arith(Op::Div, Wrapping, 8, false, 1, 0), Out::Abort);
    }

    #[test]
    fn shifts_are_products_and_floors() {
        assert_eq!(arith(Op::Shl, Checked, 8, false, 1, 7), Out::Int(128));
        assert_eq!(arith(Op::Shl, Checked, 8, false, 1, 8), Out::Abort);
        assert_eq!(arith(Op::Shl, Wrapping, 8, false, 3, 7), Out::Int(128));
        assert_eq!(arith(Op::Shl, Checked, 8, false, 0, 200), Out::Int(0));
        assert_eq!(
            arith(Op::Shl, Checked, 8, true, int(-1), 7),
            Out::Int(int(-128))
        );
        assert_eq!(arith(Op::Shl, Checked, 8, true, 1, 7), Out::Abort);
        assert_eq!(
            arith(Op::Shl, Checked, 128, true, int(-1), 127),
            Out::Int(int(i128::MIN))
        );
        assert_eq!(
            arith(Op::Shr, Checked, 8, true, int(-5), 1),
            Out::Int(int(-3))
        );
        assert_eq!(
            arith(Op::Shr, Checked, 8, true, int(-5), 300),
            Out::Int(int(-1))
        );
        assert_eq!(arith(Op::Shr, Checked, 8, false, 255, 300), Out::Int(0));
        assert_eq!(arith(Op::Shl, Checked, 8, true, 1, int(-1)), Out::Abort);
    }

    #[test]
    fn conversions_keep_the_number() {
        assert_eq!(convert(Checked, true, int(-1), 8, false), Out::Abort);
        assert_eq!(convert(Wrapping, true, int(-1), 8, false), Out::Int(255));
        assert_eq!(convert(Checked, false, 255, 8, true), Out::Abort);
        assert_eq!(convert(Wrapping, false, 255, 8, true), Out::Int(int(-1)));
        assert_eq!(convert(Checked, false, u128::MAX, 128, true), Out::Abort);
        assert_eq!(convert(Flag, true, int(-1), 64, true), Out::Bool(false));
    }

    #[test]
    fn counts_are_at_the_width() {
        assert_eq!(count(CountOp::LeadingZeros, 8, 1), 7);
        assert_eq!(count(CountOp::LeadingZeros, 8, 0), 8);
        assert_eq!(count(CountOp::TrailingZeros, 8, 0), 8);
        assert_eq!(count(CountOp::TrailingZeros, 16, 8), 3);
        assert_eq!(count(CountOp::Ones, 8, int(-1)), 8);
        assert_eq!(not(8, true, 0), int(-1));
        assert_eq!(neg(Checked, 8, true, int(-128)), Out::Abort);
        assert_eq!(neg(Checked, 8, false, 1), Out::Abort);
        assert_eq!(neg(Wrapping, 8, false, 1), Out::Int(255));
    }
}
