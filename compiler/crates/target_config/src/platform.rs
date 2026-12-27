//! The targets Proverb knows by name, with the facts `cfg` states of each
//! (`cfg.predicate`). They are rustc's own, from `targets.txt`, which
//! `cargo xtask targets` makes.

use crate::{AsmArch, CLong, CModel, Endian, PointerWidth, ScalarAlign, Target};
use std::sync::LazyLock;

/// What each line of the table holds, in order: the triple, then the value
/// of each key, with commas between several. A line that starts with `#` is
/// not a target.
pub const COLUMNS: [&str; 11] = [
    "triple",
    "target_arch",
    "target_vendor",
    "target_os",
    "target_env",
    "target_abi",
    "target_family",
    "target_feature",
    "target_has_atomic",
    "target_pointer_width",
    "target_endian",
];

const TARGETS: &str = include_str!("targets.txt");

/// Stands for a triple in the line that holds every value of each key.
pub const EVERY: &str = "#every";

/// Processors by name: the name, their architecture and the features each
/// has. `cargo xtask targets` makes this table too.
const PROCESSORS: &str = include_str!("processors.txt");

/// The machine this compiler was built for, as Cargo described it to
/// `build.rs`: used only when the table does not have it.
const HOST: &str = include_str!(concat!(env!("OUT_DIR"), "/host.txt"));

fn rows() -> impl Iterator<Item = &'static str> {
    TARGETS.lines().filter(|line| !line.starts_with('#'))
}

/// What Rust can detect on an x86-64 processor.
macro_rules! x86_features {
    ($($name:tt)*) => {
        pub const X86_FEATURES: &[&str] = &[$($name),*];

        #[cfg(target_arch = "x86_64")]
        fn detected() -> Vec<&'static str> {
            let mut found = Vec::new();
            $(if std::arch::is_x86_feature_detected!($name) {
                found.push($name);
            })*
            found
        }
    };
}
x86_features! {
    "adx" "aes" "avx" "avx2" "avx512bf16" "avx512bitalg" "avx512bw" "avx512cd" "avx512dq"
    "avx512f" "avx512fp16" "avx512ifma" "avx512vbmi" "avx512vbmi2" "avx512vl" "avx512vnni"
    "avx512vpopcntdq" "avxvnni" "bmi1" "bmi2" "cmpxchg16b" "f16c" "fma" "fxsr" "gfni" "lzcnt"
    "movbe" "pclmulqdq" "popcnt" "rdrand" "rdseed" "sha" "sse" "sse2" "sse3" "sse4.1" "sse4.2"
    "ssse3" "vaes" "vpclmulqdq" "xsave" "xsavec" "xsaveopt" "xsaves"
}

/// The features found on this machine; elsewhere than on x86-64, the ones
/// its target promises.
fn native_features() -> &'static str {
    static FOUND: LazyLock<String> = LazyLock::new(|| {
        #[cfg(target_arch = "x86_64")]
        return detected().join(",");
        #[cfg(not(target_arch = "x86_64"))]
        Platform::host()
            .values("target_feature")
            .collect::<Vec<_>>()
            .join(",")
    });
    &FOUND
}

fn column(key: &str) -> usize {
    let at = COLUMNS.iter().position(|column| *column == key);
    at.expect("a column of the table")
}

/// The values that `text`, a cell of the column `key`, lists. An empty
/// cell is the empty value, but for the facts a target may have none of.
pub fn values_in<'a>(key: &str, text: &'a str) -> impl Iterator<Item = &'a str> + use<'a> {
    let set = matches!(
        key,
        "target_family" | "target_feature" | "target_has_atomic"
    );
    text.split(',')
        .filter(move |value| !(set && value.is_empty()))
}

/// A target by name: what it is, where [`Target`] is what the compiler
/// assumes of its data.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Platform {
    columns: [&'static str; COLUMNS.len()],
}

impl Platform {
    fn new(row: &'static str) -> Self {
        let mut values = row.split('\t');
        let columns = COLUMNS.map(|_| values.next().expect("a value for each column"));
        assert!(values.next().is_none(), "more values than columns: {row}");
        Self { columns }
    }

    pub fn from_triple(triple: &str) -> Result<Self, String> {
        rows()
            .find(|row| row.split('\t').next() == Some(triple))
            .map(Self::new)
            .ok_or_else(|| {
                format!(
                    "Proverb does not know the target `{triple}`; \
                     `rustc --print target-list` prints the names it takes, \
                     such as `aarch64-unknown-linux-gnu`"
                )
            })
    }

    /// The machine this compiler runs on. Its features are the ones every
    /// machine of that name has, whatever flags the compiler was built with.
    pub fn host() -> Self {
        static FOUND: LazyLock<Platform> = LazyLock::new(|| {
            let built = Platform::new(HOST);
            Platform::from_triple(built.triple()).unwrap_or(built)
        });
        *FOUND
    }

    /// This target with the features of a processor, `native` for the one
    /// this compiler runs on. The names are LLVM's.
    pub fn on_processor(mut self, name: &str) -> Result<Self, String> {
        let features = if name == "native" {
            if self.triple() != Self::host().triple() {
                return Err(format!(
                    "the processor `native` is this machine's, not one of `{}`",
                    self.triple()
                ));
            }
            native_features()
        } else {
            let of_name = |line: &&str| line.split('\t').next() == Some(name);
            let line = PROCESSORS.lines().find(of_name);
            let mut cells = line
                .ok_or_else(|| format!("Proverb does not know the processor `{name}`"))?
                .split('\t')
                .skip(1);
            let arch = cells.next().expect("an architecture");
            if !self.is("target_arch", arch) {
                return Err(format!(
                    "`{name}` is a processor for {arch}, not for `{}`",
                    self.triple()
                ));
            }
            cells.next().expect("the features")
        };
        self.columns[column("target_feature")] = features;
        Ok(self)
    }

    pub fn triple(&self) -> &'static str {
        self.columns[0]
    }

    /// The values that hold of `key` on this target: one for most keys, any
    /// number for a family, a feature or an atomic width.
    pub fn values(&self, key: &str) -> impl Iterator<Item = &'static str> + use<> {
        let set = matches!(
            key,
            "target_family" | "target_feature" | "target_has_atomic"
        );
        self.columns[column(key)]
            .split(',')
            .filter(move |value| !(set && value.is_empty()))
    }

    fn is(&self, key: &str, value: &str) -> bool {
        self.values(key).any(|v| v == value)
    }

    /// Every value that some target or processor gives `key`.
    pub fn known(key: &str) -> impl Iterator<Item = &'static str> + use<> {
        let line = TARGETS.lines().find(|line| line.starts_with(EVERY));
        Self::new(line.expect("the table lists every value")).values(key)
    }

    /// The pointer width, the byte order and the C types of this target.
    /// The C types are those of Rust's `core::ffi`.
    pub fn target(&self) -> Target {
        let pointer_width = match self.is("target_pointer_width", "32") {
            true => PointerWidth::W32,
            false => PointerWidth::W64,
        };
        let windows = self.is("target_os", "windows");
        let signed_char =
            windows || self.is("target_vendor", "apple") || self.is("target_os", "vita");
        let unsigned_char = [
            "aarch64",
            "arm",
            "csky",
            "hexagon",
            "powerpc",
            "powerpc64",
            "riscv32",
            "riscv64",
            "s390x",
            "xtensa",
        ]
        .iter()
        .any(|arch| self.is("target_arch", arch));
        let wide_long = pointer_width == PointerWidth::W64 && !windows
            || self.is("target_arch", "wasm32") && self.is("target_os", "linux");
        Target {
            pointer_width,
            endian: match self.is("target_endian", "big") {
                true => Endian::Big,
                false => Endian::Little,
            },
            c: CModel {
                char_signed: signed_char || !unsigned_char,
                long: if wide_long { CLong::I64 } else { CLong::I32 },
            },
            scalar_align: self.scalar_align(),
            asm: None,
        }
        .with_asm(
            AsmArch::ALL
                .into_iter()
                .find(|arch| self.is("target_arch", arch.name())),
        )
    }

    /// The alignment of the scalars that C does not always align to their
    /// size. The System V ABI of 32-bit x86 aligns 64-bit scalars to 4 bytes
    /// and Microsoft's to 8, which Cygwin and UEFI follow. Apple's 32-bit Arm
    /// ABI of iOS and the C-SKY ABI have 4, and AIX has 4 for the float
    /// alone. The s390x and AMD GPU ABIs align no integer to more than 8.
    /// On m68k C aligns even an integer of 32 bits to 2, which
    /// [`ScalarAlign`] does not state: the C backend's assertions stop there.
    fn scalar_align(&self) -> ScalarAlign {
        let arch = |arch| self.is("target_arch", arch);
        let os = |os| self.is("target_os", os);
        let natural = ScalarAlign::NATURAL;
        let in_words = arch("x86") && !(os("windows") || os("cygwin") || os("uefi"))
            || arch("arm") && os("ios")
            || arch("csky");
        if in_words {
            ScalarAlign {
                u64: 4,
                f64: 4,
                ..natural
            }
        } else if arch("s390x") || arch("amdgpu") {
            ScalarAlign { u128: 8, ..natural }
        } else if os("aix") {
            ScalarAlign { f64: 4, ..natural }
        } else {
            natural
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn every_target_of_the_table_reads() {
        let mut triples = BTreeSet::new();
        for row in rows() {
            let platform = Platform::new(row);
            assert!(triples.insert(platform.triple()), "{row}");
            let width = platform.target().pointer_width.bits().to_string();
            assert!(platform.is("target_pointer_width", &width), "{row}");
            assert_eq!(platform.values("target_arch").count(), 1, "{row}");
            assert_eq!(platform.values("target_env").count(), 1, "{row}");
        }
        assert!(triples.len() > 300);
        for key in COLUMNS.into_iter().skip(1) {
            let mut every: BTreeSet<_> = rows()
                .flat_map(|row| Platform::new(row).values(key))
                .collect();
            if key == "target_feature" {
                let of_processors = PROCESSORS.lines().map(|l| l.split('\t').nth(2).unwrap());
                every.extend(of_processors.flat_map(|cell| values_in(key, cell)));
                every.extend(X86_FEATURES);
            }
            assert!(Platform::known(key).eq(every), "{key}");
        }
    }

    /// Cargo's account of this machine is the table's, but for the features
    /// that build flags add.
    #[test]
    fn the_host_is_what_cargo_says_it_is() {
        let built = Platform::new(HOST);
        let host = Platform::host();
        for key in COLUMNS.into_iter().filter(|c| *c != "target_feature") {
            assert!(built.values(key).eq(host.values(key)), "{key}");
        }
        for feature in host.values("target_feature") {
            assert!(built.is("target_feature", feature), "{feature}");
        }
        let target = Target::host();
        assert_eq!(target.pointer_width.bits(), usize::BITS);
        assert_eq!(
            target.endian == Endian::Little,
            cfg!(target_endian = "little")
        );
        assert_eq!(target.c.char_signed, std::ffi::c_char::MIN != 0);
        assert_eq!(target.c.long.bits(), std::ffi::c_long::BITS);
    }

    #[test]
    fn a_target_is_more_than_its_first_word() {
        let of = |triple| Platform::from_triple(triple).unwrap();
        let mac = of("aarch64-apple-darwin");
        assert!(mac.is("target_os", "macos") && mac.is("target_family", "unix"));
        assert!(mac.is("target_feature", "neon"));
        let win = of("x86_64-pc-windows-msvc");
        assert!(win.is("target_family", "windows") && !win.is("target_family", "unix"));
        // 32-bit pointers on a 64-bit processor
        let x32 = of("x86_64-unknown-linux-gnux32").target();
        assert_eq!(x32.pointer_width, PointerWidth::W32);
        // no vendor in the name
        assert!(of("thumbv7em-none-eabihf").is("target_arch", "arm"));
        assert!(of("aarch64-linux-android").is("target_os", "android"));
        assert!(!of("i586-unknown-linux-gnu").is("target_feature", "sse2"));
        assert_eq!(of("x86_64-unknown-none").values("target_family").count(), 0);
        for unknown in [
            "x86_64",
            "x86_64-unknown-linux",
            "msp430-none-elf",
            "",
            EVERY,
        ] {
            assert!(Platform::from_triple(unknown).is_err(), "{unknown}");
        }
    }

    #[test]
    fn a_processor_adds_its_features() {
        let linux = Platform::from_triple("x86_64-unknown-linux-gnu").unwrap();
        let v3 = linux.on_processor("x86-64-v3").unwrap();
        assert!(v3.is("target_feature", "avx2") && !v3.is("target_feature", "avx512f"));
        assert!(v3.is("target_os", "linux"));
        assert_eq!(linux.on_processor("x86-64").unwrap(), linux);
        let arm = Platform::from_triple("aarch64-unknown-linux-gnu").unwrap();
        assert!(arm.on_processor("x86-64-v3").is_err());
        assert!(linux.on_processor("pentium").is_err());
        let host = Platform::host();
        let native = host.on_processor("native").unwrap();
        for feature in host.values("target_feature") {
            assert!(native.is("target_feature", feature), "{feature}");
        }
        let other = if host == arm { linux } else { arm };
        assert!(other.on_processor("native").is_err());
    }
}
