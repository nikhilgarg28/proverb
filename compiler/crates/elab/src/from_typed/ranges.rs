//! The values an integer or `char` place may hold, for literal and range
//! patterns tested by comparisons (`ops.pat.range`, `ops.match.order`).
//!
//! A value is encoded in a `u128` that orders as the type does: an
//! unsigned integer as it is, a signed one offset by 2^127, a `char` as its
//! scalar. A set of values is a sorted list of disjoint inclusive
//! intervals.

use proverb_core::chapter13 as c;
use proverb_typed as t;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Values(Vec<(u128, u128)>);

const OFFSET: u128 = 1 << 127;

impl Values {
    /// Every value of type `ty`, when it is an integer or `char`.
    pub(super) fn of(ty: &c::Ty) -> Option<Values> {
        Some(Values(match ty {
            c::Ty::Int { width, signed, .. } => {
                let w = (*width).min(128);
                if *signed {
                    let half = 1u128 << (w - 1);
                    vec![(OFFSET - half, OFFSET + (half - 1))]
                } else if w == 128 {
                    vec![(0, u128::MAX)]
                } else {
                    vec![(0, (1u128 << w) - 1)]
                }
            }
            // the surrogates are not characters
            c::Ty::Char => vec![(0, 0xD7FF), (0xE000, 0x10_FFFF)],
            _ => return None,
        }))
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn min(&self) -> Option<u128> {
        self.0.first().map(|r| r.0)
    }

    pub(super) fn max(&self) -> Option<u128> {
        self.0.last().map(|r| r.1)
    }

    /// The values in `[lo, hi]`.
    pub(super) fn within(&self, lo: u128, hi: u128) -> Values {
        Values(
            self.0
                .iter()
                .filter(|(a, b)| *b >= lo && *a <= hi)
                .map(|(a, b)| ((*a).max(lo), (*b).min(hi)))
                .collect(),
        )
    }

    /// The values outside `[lo, hi]`.
    pub(super) fn outside(&self, lo: u128, hi: u128) -> Values {
        let mut out = vec![];
        for &(a, b) in &self.0 {
            if b < lo || a > hi {
                out.push((a, b));
                continue;
            }
            if a < lo {
                out.push((a, lo - 1));
            }
            if b > hi {
                out.push((hi + 1, b));
            }
        }
        Values(out)
    }

    /// Whether every value is in `[lo, hi]`.
    pub(super) fn inside(&self, lo: u128, hi: u128) -> bool {
        self.0.iter().all(|(a, b)| *a >= lo && *b <= hi)
    }
}

/// The encoded value of literal `lit` of type `ty`.
pub(super) fn encode(ty: &c::Ty, lit: &t::Lit) -> Option<u128> {
    match (ty, lit) {
        (c::Ty::Int { signed, .. }, t::Lit::Int(digits)) => {
            let (negative, magnitude) = match digits.strip_prefix('-') {
                Some(m) => (true, m.parse::<u128>().ok()?),
                None => (false, digits.parse::<u128>().ok()?),
            };
            match (signed, negative) {
                (false, false) => Some(magnitude),
                (false, true) => None,
                (true, false) => OFFSET.checked_add(magnitude),
                (true, true) => OFFSET.checked_sub(magnitude),
            }
        }
        (c::Ty::Char, t::Lit::Char(scalar)) => Some(u128::from(*scalar)),
        _ => None,
    }
}

/// The constant of type `ty` that `v` encodes.
pub(super) fn decode(ty: &c::Ty, v: u128) -> Option<c::Const> {
    match ty {
        c::Ty::Int {
            width,
            signed,
            size,
        } => {
            let digits = match signed {
                false => v.to_string(),
                true if v >= OFFSET => (v - OFFSET).to_string(),
                true => format!("-{}", OFFSET - v),
            };
            Some(c::Const::Int {
                value: digits.parse().ok()?,
                width: *width,
                signed: *signed,
                size: *size,
            })
        }
        c::Ty::Char => Some(c::Const::Char {
            scalar: u32::try_from(v).ok()?,
        }),
        _ => None,
    }
}

/// The interval of values a literal or range pattern matches, within the
/// type's values `all`; `None` for another pattern.
pub(super) fn interval(ty: &c::Ty, all: &Values, p: &t::PatKind) -> Option<(u128, u128)> {
    match p {
        t::PatKind::Lit(lit) => {
            let v = encode(ty, lit)?;
            Some((v, v))
        }
        t::PatKind::Range { lo, hi, inclusive } => {
            let lo = match lo {
                Some(l) => encode(ty, l)?,
                None => all.min()?,
            };
            let hi = match hi {
                Some(h) if *inclusive => encode(ty, h)?,
                // `a..b` stops before `b`; an empty one has been reported
                Some(h) => encode(ty, h)?.checked_sub(1)?,
                None => all.max()?,
            };
            Some((lo, hi))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_values_order_as_the_type_does() {
        let i8 = c::Ty::Int {
            width: 8,
            signed: true,
            size: false,
        };
        let all = Values::of(&i8).unwrap();
        let min = encode(&i8, &t::Lit::Int("-128".into())).unwrap();
        let max = encode(&i8, &t::Lit::Int("127".into())).unwrap();
        assert_eq!((all.min(), all.max()), (Some(min), Some(max)));
        assert!(encode(&i8, &t::Lit::Int("-1".into())) < encode(&i8, &t::Lit::Int("0".into())));
        assert_eq!(
            decode(&i8, min),
            Some(c::Const::Int {
                value: "-128".parse().unwrap(),
                width: 8,
                signed: true,
                size: false
            })
        );
    }

    #[test]
    fn sets_split_around_an_interval() {
        let u8 = c::Ty::Int {
            width: 8,
            signed: false,
            size: false,
        };
        let all = Values::of(&u8).unwrap();
        let out = all.outside(10, 20);
        assert_eq!(out, Values(vec![(0, 9), (21, 255)]));
        assert!(all.within(10, 20).inside(10, 20));
        assert!(!out.inside(0, 9));
        assert!(all.within(300, 400).is_empty());
        let chars = Values::of(&c::Ty::Char).unwrap();
        assert_eq!(chars.outside(0, 0xD7FF).min(), Some(0xE000));
    }
}
