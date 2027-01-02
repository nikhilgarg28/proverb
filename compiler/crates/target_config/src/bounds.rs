//! The numbers in the bounds of a struct's fields (`layout.spare.read`): what
//! an operator gives, and where a bound is among the numbers of a type.

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};

use crate::layout::Bound;

/// An operator in a bound, on `Int`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BoundOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
}

impl BoundOp {
    /// What `a` and `b` give, as the operators on `Int` do (`logic.ops.total`).
    /// None where a part is over the limit, so that the comparison isn't read.
    pub fn apply(self, a: BigInt, b: BigInt) -> Option<BigInt> {
        match self {
            BoundOp::Add => within(a + b),
            BoundOp::Sub => within(a - b),
            BoundOp::Mul => within(a * b),
            BoundOp::Div if b.is_zero() => Some(b),
            BoundOp::Div => Some(a / b),
            BoundOp::Rem if b.is_zero() => Some(a),
            BoundOp::Rem => Some(a % b),
            BoundOp::Shl => match b.to_u32() {
                Some(b @ ..=128) => within(a << b),
                _ => None,
            },
        }
    }
}

/// `n`, if it is not over the limit of 2^128.
pub fn within(n: BigInt) -> Option<BigInt> {
    (n.abs() <= BigInt::from(1u8) << 128).then_some(n)
}

/// Where a bound is among the numbers of an integer of `bytes` bytes.
pub fn place(n: &BigInt, bytes: u32, signed: bool) -> Bound {
    let low = match signed {
        true => -(BigInt::from(1u8) << (8 * bytes - 1)),
        false => BigInt::zero(),
    };
    let distance = n - low;
    if distance.is_negative() {
        return Bound::Below;
    }
    match distance.to_u128() {
        Some(d) if d <= u128::MAX >> (128 - 8 * bytes) => Bound::At(d),
        _ => Bound::Above,
    }
}
