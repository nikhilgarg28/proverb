//! Instruction-local consequences of Core's `prim_bound` obligations. Erasure
//! preserves the mode on the operation that consumed the proof. Never carry a
//! fact to another read of a mutable place or infer it from a callee's name.
use proverb_erase::{Op, Overflow};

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

#[cfg(test)]
mod tests {
    use super::*;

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
