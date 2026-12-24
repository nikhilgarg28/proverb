//! Target assumptions shared by checking, elaboration and artifact emission.
use serde::{Deserialize, Serialize};

mod platform;
pub use platform::{COLUMNS, EVERY, Platform, X86_FEATURES, values_in};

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
/// The width of C's `long` on the target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CLong {
    I32,
    I64,
}
impl CLong {
    pub const fn bits(self) -> u32 {
        match self {
            Self::I32 => 32,
            Self::I64 => 64,
        }
    }
    pub fn from_bits(bits: u32) -> Option<Self> {
        match bits {
            32 => Some(Self::I32),
            64 => Some(Self::I64),
            _ => None,
        }
    }
}

/// What the target's C ABI makes of the C types whose size or sign the C
/// standard leaves open (`trust.import.types`): whether plain `char` is
/// signed, and how wide `long` is. `int` is 32 bits and `long long` 64 on
/// every supported target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CModel {
    pub char_signed: bool,
    pub long: CLong,
}
impl CModel {
    /// Signed `char` and a pointer-sized `long` (LP64 or ILP32): the model of
    /// a target that says nothing else.
    pub const fn pointer_sized(width: PointerWidth) -> Self {
        Self {
            char_signed: true,
            long: match width {
                PointerWidth::W32 => CLong::I32,
                PointerWidth::W64 => CLong::I64,
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Target {
    pub pointer_width: PointerWidth,
    pub endian: Endian,
    pub c: CModel,
}
/// A target as JSON writes it: the C model only when it is not the
/// pointer-sized one, so Core written for such a target reads as it did
/// before the C model was part of the target. Binary formats, which have
/// no optional fields, always carry the C model ([`TargetBinary`]).
#[derive(Serialize, Deserialize)]
struct TargetJson {
    pointer_width: PointerWidth,
    endian: Endian,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    c: Option<CModel>,
}
#[derive(Serialize, Deserialize)]
struct TargetBinary {
    pointer_width: PointerWidth,
    endian: Endian,
    c: CModel,
}
impl Serialize for Target {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if s.is_human_readable() {
            TargetJson {
                pointer_width: self.pointer_width,
                endian: self.endian,
                c: (self.c != CModel::pointer_sized(self.pointer_width)).then_some(self.c),
            }
            .serialize(s)
        } else {
            TargetBinary {
                pointer_width: self.pointer_width,
                endian: self.endian,
                c: self.c,
            }
            .serialize(s)
        }
    }
}
impl<'de> Deserialize<'de> for Target {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if d.is_human_readable() {
            let t = TargetJson::deserialize(d)?;
            Ok(Self {
                pointer_width: t.pointer_width,
                endian: t.endian,
                c: t.c.unwrap_or(CModel::pointer_sized(t.pointer_width)),
            })
        } else {
            let t = TargetBinary::deserialize(d)?;
            Ok(Self {
                pointer_width: t.pointer_width,
                endian: t.endian,
                c: t.c,
            })
        }
    }
}
impl Target {
    /// A little-endian target with 64-bit pointers, signed `char` and a
    /// 64-bit `long`: the one the reference comparisons and the standard
    /// library build for.
    pub const LITTLE_64: Target = Target::new(PointerWidth::W64, Endian::Little);
    /// A target with the pointer-sized C model.
    pub const fn new(pointer_width: PointerWidth, endian: Endian) -> Self {
        Self {
            pointer_width,
            endian,
            c: CModel::pointer_sized(pointer_width),
        }
    }
    /// The target a triple names.
    pub fn from_triple(triple: &str) -> Result<Self, String> {
        Platform::from_triple(triple).map(|platform| platform.target())
    }
    pub fn host() -> Self {
        static HOST: std::sync::LazyLock<Target> =
            std::sync::LazyLock::new(|| Platform::host().target());
        *HOST
    }
}
impl Default for Target {
    fn default() -> Self {
        Self::host()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn triples_give_the_c_model_rust_gives() {
        let t = |s| Target::from_triple(s).unwrap();
        let x86 = t("x86_64-unknown-linux-gnu");
        assert_eq!(x86, Target::LITTLE_64);
        let arm = t("aarch64-unknown-linux-gnu");
        assert!(!arm.c.char_signed);
        assert_eq!(arm.c.long, CLong::I64);
        assert!(t("aarch64-apple-darwin").c.char_signed);
        let win = t("x86_64-pc-windows-msvc");
        assert!(win.c.char_signed);
        assert_eq!(win.c.long, CLong::I32);
        let i686 = t("i686-unknown-linux-gnu");
        assert_eq!(i686.pointer_width, PointerWidth::W32);
        assert_eq!(i686.c.long, CLong::I32);
        let s390 = t("s390x-unknown-linux-gnu");
        assert_eq!(s390.endian, Endian::Big);
        assert!(!s390.c.char_signed);
    }

    #[test]
    fn a_pointer_sized_model_is_not_written() {
        let json = serde_json::to_string(&Target::LITTLE_64).unwrap();
        assert_eq!(json, r#"{"pointer_width":"W64","endian":"Little"}"#);
        let arm = Target::from_triple("aarch64-unknown-linux-gnu").unwrap();
        let back: Target = serde_json::from_str(&serde_json::to_string(&arm).unwrap()).unwrap();
        assert_eq!(back, arm);
        let bytes = postcard::to_allocvec(&Target::LITTLE_64).unwrap();
        assert_eq!(
            postcard::from_bytes::<Target>(&bytes).unwrap(),
            Target::LITTLE_64
        );
        let bytes = postcard::to_allocvec(&arm).unwrap();
        assert_eq!(postcard::from_bytes::<Target>(&bytes).unwrap(), arm);
    }
}
