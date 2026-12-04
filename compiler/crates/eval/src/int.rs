//! Mathematical integers of the runtime's range: every value of a type of at
//! most 128 bits, and the intermediate results the checks need. Values above
//! `i128::MAX` arise only for `u128`, so they get a variant of their own and
//! everything else stays in one machine integer.

use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Int {
    S(i128),
    /// Above `i128::MAX`; never holds a value that `S` can.
    U(u128),
}

impl Int {
    pub fn from_u128(n: u128) -> Int {
        match i128::try_from(n) {
            Ok(i) => Int::S(i),
            Err(_) => Int::U(n),
        }
    }

    pub fn parse(text: &str) -> Option<Int> {
        if let Ok(i) = text.parse::<i128>() {
            Some(Int::S(i))
        } else {
            text.parse::<u128>().ok().map(Int::from_u128)
        }
    }

    pub fn small(self) -> Option<i128> {
        match self {
            Int::S(i) => Some(i),
            Int::U(_) => None,
        }
    }

    /// The value modulo 2^128.
    fn bits(self) -> u128 {
        match self {
            Int::S(i) => i as u128,
            Int::U(u) => u,
        }
    }

    /// As a natural number, with negatives as 0 (Lean's `Int.toNat`).
    pub fn to_nat(self) -> u128 {
        match self {
            Int::S(i) => i.max(0) as u128,
            Int::U(u) => u,
        }
    }

    fn fits(self, bits: u32, signed: bool) -> bool {
        match (self, signed) {
            (Int::S(i), true) => {
                bits == 128 || {
                    let half = 1i128 << (bits - 1);
                    -half <= i && i < half
                }
            }
            (Int::S(i), false) => i >= 0 && (bits == 128 || i < (1i128 << bits)),
            (Int::U(_), signed) => !signed && bits == 128,
        }
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        match (self, other) {
            (Int::S(a), Int::S(b)) => a.cmp(b),
            (Int::U(a), Int::U(b)) => a.cmp(b),
            (Int::U(_), Int::S(_)) => Ordering::Greater,
            (Int::S(_), Int::U(_)) => Ordering::Less,
        }
    }
}
impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Int::S(i) => i.fmt(f),
            Int::U(u) => u.fmt(f),
        }
    }
}

/// Why an integer primitive did not give a value.
#[derive(Debug, PartialEq, Eq)]
pub enum Wrong {
    /// operands outside the type, or a zero divisor: the model's `none`
    Invalid,
    /// the signed remainder of the minimum by minus one
    RemainderOverflow,
    /// a result outside the type: a checked operation's abort
    Overflow,
}

/// `integerEval` of the Lean model followed by its range check: the
/// operation `op` on the integer type of `bits` and `signed`.
pub fn eval(op: &str, bits: u32, signed: bool, x: Int, y: Int) -> Result<Int, Wrong> {
    if !x.fits(bits, signed) {
        return Err(Wrong::Invalid);
    }
    let shift = op == "shl" || op == "shr";
    if shift {
        if !matches!(y, Int::S(c) if 0 <= c && c < i128::from(bits)) {
            return Err(Wrong::Invalid);
        }
    } else if !y.fits(bits, signed) {
        return Err(Wrong::Invalid);
    }
    let mask = if bits == 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let decode = |z: u128| -> Int {
        if signed {
            let k = 128 - bits;
            Int::S(((z << k) as i128) >> k)
        } else {
            Int::from_u128(z)
        }
    };
    // Unsigned 128-bit values may not fit `i128`; every other type does, so
    // its arithmetic is checked `i128` arithmetic, and an `i128` overflow is
    // outside the type as well.
    let wide = !signed && bits == 128;
    let z = match op {
        "add" | "sub" | "mul" => {
            let z = if wide {
                let (a, b) = (x.bits(), y.bits());
                match op {
                    "add" => a.checked_add(b).map(Int::from_u128),
                    "sub" => a.checked_sub(b).map(Int::from_u128),
                    _ => a.checked_mul(b).map(Int::from_u128),
                }
            } else {
                let (a, b) = (x.small().unwrap(), y.small().unwrap());
                match op {
                    "add" => a.checked_add(b),
                    "sub" => a.checked_sub(b),
                    _ => a.checked_mul(b),
                }
                .map(Int::S)
            };
            z.ok_or(Wrong::Overflow)?
        }
        "div" | "mod" => {
            if y == Int::S(0) {
                return Err(Wrong::Invalid);
            }
            if wide {
                let (a, b) = (x.bits(), y.bits());
                Int::from_u128(if op == "div" { a / b } else { a % b })
            } else {
                let (a, b) = (x.small().unwrap(), y.small().unwrap());
                if op == "mod" {
                    if signed && b == -1 && a == min(bits) {
                        return Err(Wrong::RemainderOverflow);
                    }
                    Int::S(a.checked_rem(b).ok_or(Wrong::Overflow)?)
                } else {
                    Int::S(a.checked_div(b).ok_or(Wrong::Overflow)?)
                }
            }
        }
        "shl" => decode(((x.bits() & mask) << y.small().unwrap()) & mask),
        "shr" => {
            let c = y.small().unwrap() as u32;
            match x {
                Int::S(i) => Int::S(i >> c),
                Int::U(u) => Int::from_u128(u >> c),
            }
        }
        "band" => decode(x.bits() & y.bits() & mask),
        "bor" => decode((x.bits() | y.bits()) & mask),
        "bxor" => decode((x.bits() ^ y.bits()) & mask),
        _ => return Err(Wrong::Invalid),
    };
    if z.fits(bits, signed) {
        Ok(z)
    } else {
        Err(Wrong::Overflow)
    }
}

fn min(bits: u32) -> i128 {
    i128::MIN >> (128 - bits)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edges() {
        let s = Int::S;
        assert_eq!(eval("add", 8, false, s(255), s(1)), Err(Wrong::Overflow));
        assert_eq!(eval("sub", 8, false, s(0), s(1)), Err(Wrong::Overflow));
        assert_eq!(eval("add", 8, true, s(-128), s(-1)), Err(Wrong::Overflow));
        assert_eq!(
            eval("div", 128, true, s(i128::MIN), s(-1)),
            Err(Wrong::Overflow)
        );
        assert_eq!(
            eval("mod", 128, true, s(i128::MIN), s(-1)),
            Err(Wrong::RemainderOverflow)
        );
        assert_eq!(eval("mod", 32, true, s(-7), s(2)), Ok(s(-1)));
        assert_eq!(eval("div", 32, true, s(-7), s(2)), Ok(s(-3)));
        assert_eq!(eval("shr", 32, true, s(-7), s(1)), Ok(s(-4)));
        assert_eq!(eval("shl", 8, true, s(64), s(1)), Ok(s(-128)));
        assert_eq!(eval("bxor", 8, true, s(-1), s(1)), Ok(s(-2)));
        let max = Int::U(u128::MAX);
        assert_eq!(
            eval("sub", 128, false, max, s(1)),
            Ok(Int::U(u128::MAX - 1))
        );
        assert_eq!(eval("add", 128, false, max, s(1)), Err(Wrong::Overflow));
        assert_eq!(
            eval("mul", 64, false, s(1 << 40), s(1 << 40)),
            Err(Wrong::Overflow)
        );
        assert_eq!(eval("add", 8, false, s(256), s(0)), Err(Wrong::Invalid));
        assert_eq!(eval("shl", 8, false, s(1), s(8)), Err(Wrong::Invalid));
        assert_eq!(eval("band", 128, false, max, s(3)), Ok(s(3)));
    }
}
