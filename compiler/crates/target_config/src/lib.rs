//! Target assumptions shared by checking, elaboration and artifact emission.
use serde::{Deserialize, Serialize};

pub mod bounds;
pub mod layout;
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

/// The alignment that a declaration asks for with the number `n`
/// (`layout.repr.align`): none where it is not a power of two up to `2^28`,
/// the most that C compilers take.
pub fn alignment(n: u64) -> Option<u64> {
    (n.is_power_of_two() && n <= 1 << 28).then_some(n)
}

/// The largest alignment that every target guarantees for a static
/// (`static.align`): older program loaders align to a page at most.
pub const STATIC_ALIGN: u32 = 4096;

/// How the target's C compiler aligns, in bytes, the scalars it does not
/// always align to their size: the integers of 64 and 128 bits and the
/// float of 64 (`mach.value`). Every other scalar is aligned to its size.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ScalarAlign {
    pub u64: u32,
    pub u128: u32,
    pub f64: u32,
}
impl ScalarAlign {
    /// Every scalar aligned to its size.
    pub const NATURAL: Self = Self {
        u64: 8,
        u128: 16,
        f64: 8,
    };
    /// The alignment of an integer of `bits` bits.
    pub const fn int(self, bits: u32) -> u32 {
        match bits {
            64 => self.u64,
            128 => self.u128,
            bits => bits / 8,
        }
    }
    /// The alignment of a float of `bits` bits.
    pub const fn float(self, bits: u32) -> u32 {
        match bits {
            64 => self.f64,
            bits => bits / 8,
        }
    }
    /// Each alignment is a power of two and at most the scalar's size, so
    /// that it divides the size. A `usize` is aligned as a pointer, and
    /// lowered programs have one type for it and the integer of its width.
    pub const fn valid(self, pointer_bits: u32) -> bool {
        const fn fits(align: u32, size: u32) -> bool {
            align.is_power_of_two() && align <= size
        }
        fits(self.u64, 8)
            && fits(self.u128, 16)
            && fits(self.f64, 8)
            && self.int(pointer_bits) == pointer_bits / 8
    }
}
impl Default for ScalarAlign {
    fn default() -> Self {
        Self::NATURAL
    }
}

/// An architecture that asm code can be written for (`asm.arch`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AsmArch {
    X86_64,
    Aarch64,
    Riscv64,
}
impl AsmArch {
    pub const ALL: [AsmArch; 3] = [Self::X86_64, Self::Aarch64, Self::Riscv64];
    /// Its name after `asm`, and the value of `target_arch`.
    pub const fn name(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
        }
    }
    /// The architecture taken for a target of which only the shape is known.
    const fn usual(pointer_width: PointerWidth, endian: Endian) -> Option<Self> {
        match (pointer_width, endian) {
            (PointerWidth::W64, Endian::Little) => Some(Self::X86_64),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Target {
    pub pointer_width: PointerWidth,
    pub endian: Endian,
    pub c: CModel,
    pub scalar_align: ScalarAlign,
    /// Which asm code a build for this target can have: `foundation::arch`
    /// has the module of this architecture and no other. Always none unless
    /// the target is little-endian with 64-bit pointers.
    asm: Option<AsmArch>,
}
/// A target as JSON writes it: the C model only when it is not the
/// pointer-sized one, the alignment of scalars only when it is not their
/// size, and the architecture of asm code only when it is not the usual one,
/// so Core written for such a target reads as it did before they were part of
/// the target. Binary formats, which have no optional fields, always carry
/// all of them ([`TargetBinary`]).
#[derive(Serialize, Deserialize)]
struct TargetJson {
    pointer_width: PointerWidth,
    endian: Endian,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    c: Option<CModel>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    scalar_align: Option<ScalarAlign>,
    /// written as null for a target that has no asm code
    #[serde(default, skip_serializing_if = "Option::is_none", with = "written")]
    asm: Option<Option<AsmArch>>,
}
/// A field that may be missing, and whose value may be null.
mod written {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<T: Serialize, S: Serializer>(
        value: &Option<Option<T>>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        value.as_ref().and_then(Option::as_ref).serialize(s)
    }
    pub fn deserialize<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Option<Option<T>>, D::Error> {
        Option::deserialize(d).map(Some)
    }
}
#[derive(Serialize, Deserialize)]
struct TargetBinary {
    pointer_width: PointerWidth,
    endian: Endian,
    c: CModel,
    scalar_align: ScalarAlign,
    asm: Option<AsmArch>,
}
impl Serialize for Target {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if s.is_human_readable() {
            TargetJson {
                pointer_width: self.pointer_width,
                endian: self.endian,
                c: (self.c != CModel::pointer_sized(self.pointer_width)).then_some(self.c),
                scalar_align: (self.scalar_align != ScalarAlign::NATURAL)
                    .then_some(self.scalar_align),
                asm: (self.asm != AsmArch::usual(self.pointer_width, self.endian))
                    .then_some(self.asm),
            }
            .serialize(s)
        } else {
            TargetBinary {
                pointer_width: self.pointer_width,
                endian: self.endian,
                c: self.c,
                scalar_align: self.scalar_align,
                asm: self.asm,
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
                scalar_align: t.scalar_align.unwrap_or_default(),
                asm: AsmArch::usual(t.pointer_width, t.endian),
            }
            .with_asm(match t.asm {
                Some(asm) => asm,
                None => AsmArch::usual(t.pointer_width, t.endian),
            }))
        } else {
            let t = TargetBinary::deserialize(d)?;
            Ok(Self {
                pointer_width: t.pointer_width,
                endian: t.endian,
                c: t.c,
                scalar_align: t.scalar_align,
                asm: None,
            }
            .with_asm(t.asm))
        }
    }
}
impl Target {
    /// x86-64 as Linux has it, little-endian with 64-bit pointers, signed
    /// `char` and a 64-bit `long`: the one the reference comparisons and the standard
    /// library build for.
    pub const LITTLE_64: Target = Target::new(PointerWidth::W64, Endian::Little);
    /// A target with the pointer-sized C model, scalars aligned to their
    /// size and the usual architecture for asm code.
    pub const fn new(pointer_width: PointerWidth, endian: Endian) -> Self {
        Self {
            pointer_width,
            endian,
            c: CModel::pointer_sized(pointer_width),
            scalar_align: ScalarAlign::NATURAL,
            asm: AsmArch::usual(pointer_width, endian),
        }
    }
    /// The architecture that asm code in a build for this target is for.
    pub const fn asm(self) -> Option<AsmArch> {
        self.asm
    }
    /// This target with the asm code of an architecture, if it has the shape
    /// that `foundation::arch` is written for.
    pub fn with_asm(self, asm: Option<AsmArch>) -> Self {
        let shape = (self.pointer_width, self.endian) == (PointerWidth::W64, Endian::Little);
        Self {
            asm: asm.filter(|_| shape),
            ..self
        }
    }
    /// This target with pointers of another width.
    pub fn with_pointer_width(self, pointer_width: PointerWidth) -> Self {
        Self {
            pointer_width,
            ..self
        }
        .with_asm(self.asm)
    }
    /// This target with another order of bytes.
    pub fn with_endian(self, endian: Endian) -> Self {
        Self { endian, ..self }.with_asm(self.asm)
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
    fn asm_code_is_for_three_architectures_of_one_shape() {
        for (triple, asm) in [
            ("x86_64-unknown-linux-gnu", Some(AsmArch::X86_64)),
            ("x86_64-unknown-linux-gnux32", None),
            ("aarch64-apple-darwin", Some(AsmArch::Aarch64)),
            ("aarch64_be-unknown-linux-gnu", None),
            ("riscv64gc-unknown-linux-gnu", Some(AsmArch::Riscv64)),
            ("riscv32gc-unknown-linux-gnu", None),
            ("powerpc64le-unknown-linux-gnu", None),
            ("wasm32-unknown-unknown", None),
        ] {
            assert_eq!(Target::from_triple(triple).unwrap().asm(), asm, "{triple}");
        }
        let arm = Target::from_triple("aarch64-unknown-linux-gnu").unwrap();
        assert_eq!(arm.with_endian(Endian::Big).asm(), None);
        assert_eq!(arm.with_pointer_width(PointerWidth::W32).asm(), None);
    }

    /// What clang gives `_Alignof` for `unsigned long long`, `unsigned
    /// __int128` and `double`, which rustc's data layouts repeat. The C backend's own 128-bit integer, where C
    /// has none, is aligned to 16.
    #[test]
    fn triples_align_scalars_as_their_c_compiler_does() {
        for (triple, u64, u128, f64) in [
            ("x86_64-unknown-linux-gnu", 8, 16, 8),
            ("i686-unknown-linux-gnu", 4, 16, 4),
            ("i586-unknown-linux-gnu", 4, 16, 4),
            ("i686-linux-android", 4, 16, 4),
            ("i686-apple-darwin", 4, 16, 4),
            ("i686-pc-windows-msvc", 8, 16, 8),
            ("i686-pc-windows-gnu", 8, 16, 8),
            ("i686-unknown-uefi", 8, 16, 8),
            ("armv7-unknown-linux-gnueabihf", 8, 16, 8),
            ("thumbv7em-none-eabihf", 8, 16, 8),
            ("armv7s-apple-ios", 4, 16, 4),
            ("armv7k-apple-watchos", 8, 16, 8),
            ("csky-unknown-linux-gnuabiv2", 4, 16, 4),
            ("aarch64-unknown-linux-gnu", 8, 16, 8),
            ("riscv32gc-unknown-linux-gnu", 8, 16, 8),
            ("powerpc-unknown-linux-gnu", 8, 16, 8),
            ("powerpc64-ibm-aix", 8, 16, 4),
            ("s390x-unknown-linux-gnu", 8, 8, 8),
            ("wasm32-unknown-unknown", 8, 16, 8),
        ] {
            let t = Target::from_triple(triple).unwrap();
            assert_eq!(t.scalar_align, ScalarAlign { u64, u128, f64 }, "{triple}");
            assert!(t.scalar_align.valid(t.pointer_width.bits()), "{triple}");
        }
    }

    #[test]
    fn an_alignment_divides_the_size_and_a_usize_is_aligned_as_a_pointer() {
        let natural = ScalarAlign::NATURAL;
        for bits in [32, 64] {
            assert!(natural.valid(bits));
            for bad in [
                ScalarAlign { u64: 16, ..natural },
                ScalarAlign {
                    u128: 12,
                    ..natural
                },
                ScalarAlign { f64: 0, ..natural },
            ] {
                assert!(!bad.valid(bits), "{bad:?}");
            }
        }
        let words = ScalarAlign { u64: 4, ..natural };
        assert!(words.valid(32) && !words.valid(64));
        assert_eq!((words.int(64), words.int(32), words.float(64)), (4, 4, 8));
    }

    /// Rust aligns the integer of 64 bits and the float as C does on every
    /// host, and that of 128 bits where C has one.
    #[test]
    fn the_host_aligns_scalars_as_rust_does() {
        let host = Target::host().scalar_align;
        assert_eq!(host.u64 as usize, align_of::<u64>());
        assert_eq!(host.f64 as usize, align_of::<f64>());
        if usize::BITS == 64 {
            assert_eq!(host.u128 as usize, align_of::<u128>());
        }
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
        let i686 = Target::from_triple("i686-unknown-linux-gnu").unwrap();
        let json = serde_json::to_string(&i686).unwrap();
        assert_eq!(
            json,
            r#"{"pointer_width":"W32","endian":"Little","scalar_align":{"u64":4,"u128":16,"f64":4}}"#
        );
        assert_eq!(serde_json::from_str::<Target>(&json).unwrap(), i686);
        let power = Target::from_triple("powerpc64le-unknown-linux-gnu").unwrap();
        let json = serde_json::to_string(&power).unwrap();
        assert!(json.contains(r#""asm":null"#), "{json}");
        assert_eq!(serde_json::from_str::<Target>(&json).unwrap(), power);
        let bytes = postcard::to_allocvec(&i686).unwrap();
        assert_eq!(postcard::from_bytes::<Target>(&bytes).unwrap(), i686);
    }
}
