//! Target assumptions shared by checking, elaboration and artifact emission.
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PointerWidth {
    W32,
    W64,
}
impl PointerWidth {
    pub const fn bits(self) -> u32 {
        match self {
            Self::W32 => 32,
            Self::W64 => 64,
        }
    }
    pub fn from_bits(bits: u32) -> Option<Self> {
        match bits {
            32 => Some(Self::W32),
            64 => Some(Self::W64),
            _ => None,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Endian {
    Little,
    Big,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Target {
    pub pointer_width: PointerWidth,
    pub endian: Endian,
}
impl Target {
    /// A little-endian target with 64-bit pointers: the one the reference
    /// comparisons and the standard library build for.
    pub const LITTLE_64: Target = Target {
        pointer_width: PointerWidth::W64,
        endian: Endian::Little,
    };
    pub fn host() -> Self {
        Self {
            pointer_width: PointerWidth::from_bits(usize::BITS)
                .expect("supported host pointer width"),
            endian: if cfg!(target_endian = "little") {
                Endian::Little
            } else {
                Endian::Big
            },
        }
    }
}
impl Default for Target {
    fn default() -> Self {
        Self::host()
    }
}
