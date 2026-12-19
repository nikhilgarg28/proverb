//! Instruction-local consequences of checked arithmetic and projections.
//! Never carry a fact to another read of a mutable place or infer it from a
//! callee's name.
use proverb_erase::{Op, Operand, Overflow};

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum NoWrap {
    None,
    Signed,
    Unsigned,
    Both,
}

impl NoWrap {
    pub(super) fn suffix(self) -> &'static str {
        match self {
            Self::None => "",
            Self::Signed => " nsw",
            Self::Unsigned => " nuw",
            Self::Both => " nuw nsw",
        }
    }

    /// Only for add, sub, mul and signed negation (0 - x).
    pub(super) fn arithmetic(mode: Overflow, signed: bool) -> Self {
        match (mode, signed) {
            (Overflow::Proved, true) => Self::Signed,
            (Overflow::Proved, false) => Self::Unsigned,
            _ => Self::None,
        }
    }

    /// Called only for trunc. A proved conversion preserves the mathematical
    /// value. LLVM needs the dropped bits to be zero (nuw) or copies of the
    /// retained sign bit (nsw). An unsigned target can have its top bit set
    /// even when the source was signed. A signed target with an unsigned
    /// source fits both ranges.
    pub(super) fn trunc(mode: Overflow, from_signed: bool, to_signed: bool) -> Self {
        match (mode, from_signed, to_signed) {
            (Overflow::Proved, _, false) => Self::Unsigned,
            (Overflow::Proved, true, true) => Self::Signed,
            (Overflow::Proved, false, true) => Self::Both,
            _ => Self::None,
        }
    }
}

/// Core requires both y != 0 and !(x == MIN && y == -1) for signed
/// division *and* remainder. LLVM srem also needs the latter exclusion.
/// Neither proof promises divisibility (LLVM's `exact`).
pub(super) fn defined_signed_division(op: Op, mode: Overflow) -> bool {
    matches!((op, mode), (Op::Div | Op::Mod, Overflow::Proved))
}

/// A fixed array with storage. Native layout caps the *whole* object at
/// i32::MAX bytes. For a positive stride this also bounds the element count.
/// No claim about the provenance or exclusivity of the base pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ArrayBound(u64);

impl ArrayBound {
    pub(super) fn new(length: u64, stride: u32) -> Option<Self> {
        (stride != 0 && length > 0 && length <= i32::MAX as u64 / u64::from(stride))
            .then_some(Self(length))
    }

    /// Both the byte offset and the range length lie in [0, i32::MAX].
    pub(super) fn flags(bound: Option<Self>) -> NoWrap {
        if bound.is_some() {
            NoWrap::Both
        } else {
            NoWrap::None
        }
    }

    /// Core checks i < length for Elem and lo <= hi <= length for Range.
    pub(super) fn limit(self, use_: IndexUse) -> u64 {
        match use_ {
            IndexUse::Element => self.0,
            IndexUse::Endpoint => self.0 + 1,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum IndexUse {
    Element,
    Endpoint,
}

/// A count below the operand width rules out LLVM shift poison. It says
/// nothing about lost high bits, so checked and flag left shifts still
/// have to compute whether the mathematical result fits.
pub(super) fn direct_shift(op: Op, mode: Overflow, bits: u32, count: &Operand) -> Option<u32> {
    match (op, mode) {
        (Op::Shr, Overflow::Checked | Overflow::Proved | Overflow::Wrapping)
        | (Op::Shl, Overflow::Proved | Overflow::Wrapping) => {}
        _ => return None,
    }
    let n = match count {
        Operand::U32(n) => *n,
        // Negative signed counts and large 128-bit counts fail conversion.
        Operand::Integer { value, .. } => u32::try_from(value.bits()).ok()?,
        _ => return None,
    };
    (n < bits).then_some(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn element_and_endpoint_bounds_require_a_represented_layout() {
        for (n, size) in [(0, 8), (100, 0), (1 << 29, 4), (u64::MAX, u32::MAX)] {
            assert_eq!(ArrayBound::new(n, size), None);
        }
        assert_eq!(ArrayBound::flags(None), NoWrap::None);
        for stride in [1, 2, 3, 8, 16, 1024] {
            let len = (i32::MAX as u64) / u64::from(stride);
            let bound = ArrayBound::new(len, stride).unwrap();
            assert_eq!(bound.limit(IndexUse::Element), len);
            assert_eq!(bound.limit(IndexUse::Endpoint), len + 1);
            assert!(ArrayBound::new(len + 1, stride).is_none());
        }
    }

    #[test]
    fn direct_shifts_preserve_large_counts_and_checked_left_shifts() {
        use proverb_erase::IntegerValue;
        for width in [8, 16, 32, 64, 128] {
            for count in 0..=256 {
                let n = Operand::U32(count);
                let small = (count < width).then_some(count);
                for mode in [Overflow::Checked, Overflow::Wrapping, Overflow::Proved] {
                    assert_eq!(direct_shift(Op::Shr, mode, width, &n), small);
                }
                for mode in [Overflow::Checked, Overflow::Flag] {
                    assert_eq!(direct_shift(Op::Shl, mode, width, &n), None);
                }
                assert_eq!(direct_shift(Op::Shl, Overflow::Wrapping, width, &n), small);
            }
        }
        for value in [IntegerValue::Signed(-1), IntegerValue::Unsigned(1 << 100)] {
            let n = Operand::Integer {
                bits: 128,
                signed: matches!(value, IntegerValue::Signed(_)),
                value,
            };
            assert_eq!(direct_shift(Op::Shr, Overflow::Wrapping, 64, &n), None);
        }
    }

    #[test]
    fn every_fitting_16_to_8_conversion_satisfies_each_emitted_flag() {
        for from in [false, true] {
            for to in [false, true] {
                let flags = NoWrap::trunc(Overflow::Proved, from, to);
                let mut all_zero = true;
                let mut all_sign = true;
                for bits in 0..=u16::MAX {
                    let value = if from {
                        i32::from(bits as i16)
                    } else {
                        i32::from(bits)
                    };
                    let fits = if to {
                        i8::try_from(value).is_ok()
                    } else {
                        u8::try_from(value).is_ok()
                    };
                    if !fits {
                        continue;
                    }
                    all_zero &= u16::from(bits as u8) == bits;
                    all_sign &= i16::from(bits as i8) as u16 == bits;
                }
                assert_eq!(flags.suffix().contains("nuw"), all_zero);
                assert_eq!(flags.suffix().contains("nsw"), all_sign);
            }
        }
    }

    #[test]
    fn no_facts_without_the_corresponding_obligation() {
        for mode in [Overflow::Checked, Overflow::Flag, Overflow::Wrapping] {
            for from in [false, true] {
                assert_eq!(NoWrap::arithmetic(mode, from).suffix(), "");
                for to in [false, true] {
                    assert_eq!(NoWrap::trunc(mode, from, to).suffix(), "");
                }
            }
            for op in [Op::Div, Op::Mod] {
                assert!(!defined_signed_division(op, mode));
            }
        }
        assert!(!defined_signed_division(Op::Shr, Overflow::Proved));
    }
}
