//! The two kinds of number `linear` computes with.
//!
//! `i128` is the fast one. It is used only while every constant and
//! coefficient is at most 2^62 in size: two such numbers can be multiplied,
//! and two such products added, without leaving `i128`, so no step between
//! two checks of the bound can overflow. `BigInt` has no limit, and is used
//! for a problem in which a number leaves that range.

use num_bigint::{BigInt, BigUint};
use num_traits::{Euclid, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::fmt::Debug;

pub(super) trait Number: Clone + PartialEq + Debug {
    fn of_u64(n: u64) -> Self;
    /// `None` if the number cannot be held.
    fn of_big(n: &BigUint) -> Option<Self>;
    /// Whether the number is small enough that the next steps cannot
    /// overflow.
    fn within(&self) -> bool;
    fn zero() -> Self;
    fn one() -> Self;
    fn minus_one() -> Self;
    fn is_zero(&self) -> bool;
    /// Whether this is 1 or -1.
    fn is_unit(&self) -> bool;
    fn sign(&self) -> Ordering;
    fn add(&self, o: &Self) -> Self;
    fn mul(&self, o: &Self) -> Self;
    fn neg(&self) -> Self;
    /// The greatest common divisor of the two magnitudes; 0 if both are 0.
    fn gcd(&self, o: &Self) -> Self;
    /// `self / d`, where `d` divides `self` exactly.
    fn div_exact(&self, d: &Self) -> Self;
    /// Division rounding toward negative infinity, for a positive `d`.
    fn div_euclid(&self, d: &Self) -> Self;
    /// The remainder, from 0 up to `d`, for a positive `d`.
    fn rem_euclid(&self, d: &Self) -> Self;
}

/// The bound on `i128` numbers.
const BOUND: u128 = 1 << 62;

impl Number for i128 {
    fn of_u64(n: u64) -> Self {
        n.into()
    }
    fn of_big(n: &BigUint) -> Option<Self> {
        n.to_i128()
    }
    fn within(&self) -> bool {
        self.unsigned_abs() <= BOUND
    }
    fn zero() -> Self {
        0
    }
    fn one() -> Self {
        1
    }
    fn minus_one() -> Self {
        -1
    }
    fn is_zero(&self) -> bool {
        *self == 0
    }
    fn is_unit(&self) -> bool {
        *self == 1 || *self == -1
    }
    fn sign(&self) -> Ordering {
        self.cmp(&0)
    }
    fn add(&self, o: &Self) -> Self {
        self + o
    }
    fn mul(&self, o: &Self) -> Self {
        self * o
    }
    fn neg(&self) -> Self {
        -self
    }
    fn gcd(&self, o: &Self) -> Self {
        let (mut a, mut b) = (self.abs(), o.abs());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    }
    fn div_exact(&self, d: &Self) -> Self {
        self / d
    }
    fn div_euclid(&self, d: &Self) -> Self {
        i128::div_euclid(*self, *d)
    }
    fn rem_euclid(&self, d: &Self) -> Self {
        i128::rem_euclid(*self, *d)
    }
}

impl Number for BigInt {
    fn of_u64(n: u64) -> Self {
        n.into()
    }
    fn of_big(n: &BigUint) -> Option<Self> {
        Some(n.clone().into())
    }
    fn within(&self) -> bool {
        true
    }
    fn zero() -> Self {
        BigInt::ZERO
    }
    fn one() -> Self {
        1.into()
    }
    fn minus_one() -> Self {
        (-1).into()
    }
    fn is_zero(&self) -> bool {
        Zero::is_zero(self)
    }
    fn is_unit(&self) -> bool {
        self.magnitude().to_u8() == Some(1)
    }
    fn sign(&self) -> Ordering {
        self.sign().cmp(&num_bigint::Sign::NoSign)
    }
    fn add(&self, o: &Self) -> Self {
        self + o
    }
    fn mul(&self, o: &Self) -> Self {
        self * o
    }
    fn neg(&self) -> Self {
        -self
    }
    fn gcd(&self, o: &Self) -> Self {
        let (mut a, mut b) = (self.abs(), o.abs());
        while !Zero::is_zero(&b) {
            let r = &a % &b;
            (a, b) = (b, r);
        }
        a
    }
    fn div_exact(&self, d: &Self) -> Self {
        self / d
    }
    fn div_euclid(&self, d: &Self) -> Self {
        Euclid::div_euclid(self, d)
    }
    fn rem_euclid(&self, d: &Self) -> Self {
        Euclid::rem_euclid(self, d)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> i64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (self.0 >> 1) as i64
        }
        /// Values within the bound, and some at it.
        fn num(&mut self) -> i128 {
            let r = self.next();
            let v = match r % 3 {
                0 => i128::from(r >> 40),
                1 => (BOUND as i128) - i128::from(r % 5),
                _ => i128::from(r >> 1),
            };
            if r & (1 << 20) == 0 { v } else { -v }
        }
    }

    /// The two kinds give the same values, on numbers within the bound.
    #[test]
    fn the_same_values_within_the_bound() {
        let mut rng = Rng(7);
        let b = |v: i128| BigInt::from(v);
        for _ in 0..20000 {
            let (x, y) = (rng.num(), rng.num());
            assert!(x.within() && y.within());
            assert_eq!(b(x.add(&y)), b(x).add(&b(y)));
            assert_eq!(b(x.mul(&y)), Number::mul(&b(x), &b(y)));
            assert_eq!(b(Number::neg(&x)), Number::neg(&b(x)));
            assert_eq!(Number::sign(&x), Number::sign(&b(x)));
            assert_eq!(x.is_unit(), Number::is_unit(&b(x)));
            assert_eq!(b(Number::gcd(&x, &y)), Number::gcd(&b(x), &b(y)));
            if y > 0 {
                assert_eq!(
                    b(Number::div_euclid(&x, &y)),
                    Number::div_euclid(&b(x), &b(y))
                );
                assert_eq!(
                    b(Number::rem_euclid(&x, &y)),
                    Number::rem_euclid(&b(x), &b(y))
                );
                assert_eq!(Number::div_exact(&x.mul(&y), &y), x);
            }
        }
    }

    #[test]
    fn the_bound() {
        assert!((BOUND as i128).within() && (-(BOUND as i128)).within());
        assert!(!(BOUND as i128 + 1).within() && !(-(BOUND as i128) - 1).within());
        let past: BigUint = BigUint::from(u128::MAX) + 1u32;
        assert_eq!(<i128 as Number>::of_big(&past), None);
        assert!(<BigInt as Number>::of_big(&past).unwrap().within());
    }
}
