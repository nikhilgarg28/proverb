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
    /// The C model of the machine this compiler runs on, as Rust's
    /// `core::ffi` describes it.
    pub fn host() -> Self {
        let unsigned_char = cfg!(all(
            any(
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
                target_arch = "riscv32",
                target_arch = "riscv64",
                target_arch = "s390x",
            ),
            not(any(target_vendor = "apple", target_os = "windows")),
        ));
        Self {
            char_signed: !unsigned_char,
            long: if cfg!(target_os = "windows") || usize::BITS == 32 {
                CLong::I32
            } else {
                CLong::I64
            },
        }
    }
}

/// The architectures a target triple may name, with what each fixes: the
/// pointer width, the byte order, and whether C's plain `char` is unsigned
/// there unless the vendor or OS says otherwise (as in Rust's `core::ffi`).
const ARCHES: &[(&str, PointerWidth, Endian, bool)] = &[
    ("x86_64", PointerWidth::W64, Endian::Little, false),
    ("i686", PointerWidth::W32, Endian::Little, false),
    ("i586", PointerWidth::W32, Endian::Little, false),
    ("aarch64", PointerWidth::W64, Endian::Little, true),
    ("aarch64_be", PointerWidth::W64, Endian::Big, true),
    ("arm", PointerWidth::W32, Endian::Little, true),
    ("armv7", PointerWidth::W32, Endian::Little, true),
    ("thumbv7em", PointerWidth::W32, Endian::Little, true),
    ("riscv32gc", PointerWidth::W32, Endian::Little, true),
    ("riscv32imac", PointerWidth::W32, Endian::Little, true),
    ("riscv64gc", PointerWidth::W64, Endian::Little, true),
    ("powerpc", PointerWidth::W32, Endian::Big, true),
    ("powerpc64", PointerWidth::W64, Endian::Big, true),
    ("powerpc64le", PointerWidth::W64, Endian::Little, true),
    ("s390x", PointerWidth::W64, Endian::Big, true),
    ("wasm32", PointerWidth::W32, Endian::Little, false),
    ("wasm64", PointerWidth::W64, Endian::Little, false),
];

impl Target {
    /// The target a triple `arch-vendor-os[-env]` names: its architecture
    /// gives the pointer width, the byte order and the sign of `char`
    /// (signed on Apple and Windows targets whatever the architecture), and
    /// `long` is 32 bits on Windows and on 32-bit targets, else 64.
    pub fn from_triple(triple: &str) -> Result<Self, String> {
        let parts: Vec<&str> = triple.split('-').collect();
        if parts.len() < 3 || parts.iter().any(|p| p.is_empty()) {
            return Err(format!(
                "`{triple}` is not a target triple of the form arch-vendor-os"
            ));
        }
        let (arch, vendor, os) = (parts[0], parts[1], parts[2]);
        let Some(&(_, pointer_width, endian, unsigned_char)) =
            ARCHES.iter().find(|(a, ..)| *a == arch)
        else {
            return Err(format!("the target architecture `{arch}` is not supported"));
        };
        let windows = os == "windows";
        Ok(Self {
            pointer_width,
            endian,
            c: CModel {
                char_signed: !unsigned_char || vendor == "apple" || windows,
                long: if windows || pointer_width == PointerWidth::W32 {
                    CLong::I32
                } else {
                    CLong::I64
                },
            },
        })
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
    pub fn host() -> Self {
        Self {
            pointer_width: PointerWidth::from_bits(usize::BITS)
                .expect("supported host pointer width"),
            endian: if cfg!(target_endian = "little") {
                Endian::Little
            } else {
                Endian::Big
            },
            c: CModel::host(),
        }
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
        assert!(Target::from_triple("mips-unknown-linux-gnu").is_err());
        assert!(Target::from_triple("x86_64").is_err());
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
