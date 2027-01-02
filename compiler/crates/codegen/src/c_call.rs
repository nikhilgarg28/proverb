//! How C passes values to a function and takes one back, for the backends that
//! write machine code themselves. Every value that crosses is made of integers,
//! `bool`s and addresses, and each convention here passes those in the integer
//! registers and on the stack.
use crate::native_layout::Layout;
use proverb_erase::{Function, Mode, Program, Type, TypeId};

/// What C's compilers on a platform agree on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convention {
    /// x86-64 on every system but Windows (System V).
    X86_64,
    /// 64-bit ARM as ARM defines it (AAPCS64), which Linux uses.
    Arm64,
    /// 64-bit ARM on Apple's systems, which differ from ARM's definition.
    AppleArm64,
}

impl Convention {
    /// That of the machine this runs on, or `None` where no backend that writes
    /// machine code knows the platform.
    pub const fn host() -> Option<Self> {
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            Some(Self::X86_64)
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            Some(Self::Arm64)
        } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Self::AppleArm64)
        } else {
            None
        }
    }
    /// The integer registers for arguments.
    fn registers(self) -> usize {
        match self {
            Self::X86_64 => 6,
            Self::Arm64 | Self::AppleArm64 => 8,
        }
    }
    /// Whether a caller fills the register of an argument of 8 or 16 bits, so
    /// that a callee may rely on all of it. ARM leaves the rest of it open.
    pub fn extends_arguments(self) -> bool {
        match self {
            Self::X86_64 | Self::AppleArm64 => true,
            Self::Arm64 => false,
        }
    }
    /// The same of a callee and its result.
    pub fn extends_results(self) -> bool {
        match self {
            Self::X86_64 | Self::Arm64 => false,
            Self::AppleArm64 => true,
        }
    }
}

/// How one argument or result crosses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    /// It has no bytes, and C sees nothing.
    Void,
    /// A number or an address: an argument of its own, or one register.
    Scalar,
    /// A borrowed slice: the address of its elements, then its length as a
    /// `size_t`. Two arguments (`foreign.borrow`), or a struct as the result
    /// (`foreign.borrow.result`).
    Slice,
    /// A struct of up to 16 bytes, as this many words of 8 bytes, a register
    /// each. On ARM a struct that does not fit in the registers that are left
    /// goes to the stack whole, and so does every argument after it: the
    /// `skipped` registers before it stay unused, and the words follow each
    /// other on the stack as arguments of their own would.
    Words { count: usize, skipped: usize },
    /// A struct of this many bytes, in the stack's own copy.
    Stack(u32),
    /// The address of a struct: of a copy that the caller made for the callee,
    /// or of where the callee writes its result.
    Address,
}

/// How a C function takes its arguments and gives its result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Passing {
    pub args: Vec<Pass>,
    pub result: Pass,
}

/// The type that C sees for a parameter: a value as [`Program::c_value`] says,
/// and a borrow as it is.
pub fn seen(p: &Program, mode: Mode, ty: TypeId) -> TypeId {
    match mode {
        Mode::Value => p.c_value(ty).1,
        Mode::Shared | Mode::Mutable => ty,
    }
}

impl Passing {
    /// For the C function that `f` is or calls (`Function::c_params`).
    pub fn new(convention: Convention, p: &Program, layouts: &[Layout], f: &Function) -> Self {
        let params = f.c_params().iter().map(|a| {
            let ty = f.locals[a.local.0].ty;
            (a.mode, seen(p, a.mode, ty))
        });
        Self::of(convention, p, layouts, params, p.c_value(f.result).1)
    }

    fn of(
        convention: Convention,
        p: &Program,
        layouts: &[Layout],
        params: impl Iterator<Item = (Mode, TypeId)>,
        result: TypeId,
    ) -> Self {
        let size = |t: TypeId| layouts[t.0].size;
        let words = |t: TypeId| size(t).div_ceil(8) as usize;
        let result = if p.zero_sized(result) {
            Pass::Void
        } else if !aggregate(p, result) {
            Pass::Scalar
        } else if matches!(p.types[result.0], Type::Slice(_)) {
            Pass::Slice
        } else if size(result) <= 16 {
            let count = words(result);
            Pass::Words { count, skipped: 0 }
        } else {
            Pass::Address
        };
        let registers = convention.registers();
        // ARM has a register of its own for the address of a result.
        let mut used = match convention {
            Convention::X86_64 => usize::from(result == Pass::Address),
            Convention::Arm64 | Convention::AppleArm64 => 0,
        };
        let args = params.map(|(mode, t)| {
            let lent = mode != Mode::Value;
            // A borrow is an address even if the type has no bytes
            // (`foreign.borrow`, `foreign.callback`).
            let (pass, takes) = if p.zero_sized(t) && !lent {
                (Pass::Void, 0)
            } else if lent && matches!(p.types[t.0], Type::Slice(_)) {
                (Pass::Slice, 2)
            } else if lent || !aggregate(p, t) {
                (Pass::Scalar, 1)
            } else {
                let count = words(t);
                let left = registers - used;
                let fits = size(t) <= 16 && count <= left;
                match convention {
                    _ if fits => (Pass::Words { count, skipped: 0 }, count),
                    // Later arguments still use the registers that are left.
                    Convention::X86_64 => (Pass::Stack(size(t)), 0),
                    Convention::Arm64 | Convention::AppleArm64 if size(t) <= 16 => {
                        let skipped = left;
                        (Pass::Words { count, skipped }, left)
                    }
                    Convention::Arm64 | Convention::AppleArm64 => (Pass::Address, 1),
                }
            };
            used = (used + takes).min(registers);
            pass
        });
        Self {
            args: args.collect(),
            result,
        }
    }
}

/// Whether a value has parts, so that C passes it as a struct.
fn aggregate(p: &Program, t: TypeId) -> bool {
    match p.types[t.0] {
        Type::Struct(_) | Type::Enum(_) | Type::Array(..) | Type::Slice(_) => true,
        Type::U32
        | Type::Integer { .. }
        | Type::Float(_)
        | Type::Bool
        | Type::Char
        | Type::Unit
        | Type::Pointer(_)
        | Type::FnPtr(..)
        | Type::ForeignFn => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_layout::layouts;
    use proverb_erase::{Field, Linkage, Struct};

    const NUMBER: TypeId = TypeId(0);
    const SLICE: TypeId = TypeId(1);

    /// The type of a struct of `n` `u32`s.
    fn record(n: usize) -> TypeId {
        TypeId(1 + n)
    }

    fn passing(convention: Convention, params: &[(Mode, TypeId)], result: TypeId) -> Passing {
        let structs = (1..=6).map(|n| Struct {
            name: format!("Record{n}"),
            linkage: Linkage::C,
            copy: true,
            discard: true,
            has_erased_fields: false,
            foreign: false,
            align: None,
            shared_writes: false,
            fixed: false,
            numbers: vec![],
            fields: (0..n)
                .map(|i| Field {
                    name: format!("field{i}"),
                    ty: NUMBER,
                })
                .collect(),
        });
        let p = Program {
            types: [Type::U32, Type::Slice(NUMBER)]
                .into_iter()
                .chain((0..6).map(Type::Struct))
                .collect(),
            structs: structs.collect(),
            ..Program::default()
        };
        let layouts = layouts(&p).unwrap();
        Passing::of(convention, &p, &layouts, params.iter().copied(), result)
    }

    /// A struct of `fields` `u32`s after `before` numbers, and a number after
    /// it: how the struct is passed.
    fn after(convention: Convention, before: usize, fields: usize) -> Pass {
        let mut params = vec![(Mode::Value, NUMBER); before];
        params.push((Mode::Value, record(fields)));
        params.push((Mode::Value, NUMBER));
        let passing = passing(convention, &params, NUMBER);
        assert_eq!(passing.args.len(), before + 2);
        passing.args[before]
    }

    fn words(count: usize, skipped: usize) -> Pass {
        Pass::Words { count, skipped }
    }

    #[test]
    fn a_struct_that_does_not_fit_in_the_registers_goes_to_the_stack_whole() {
        let x86 = Convention::X86_64;
        assert_eq!(after(x86, 4, 4), words(2, 0));
        assert_eq!(after(x86, 5, 4), Pass::Stack(16));
        assert_eq!(after(x86, 5, 2), words(1, 0));
        assert_eq!(after(x86, 6, 2), Pass::Stack(8));
        assert_eq!(after(x86, 0, 5), Pass::Stack(20));
        for arm in [Convention::Arm64, Convention::AppleArm64] {
            assert_eq!(after(arm, 6, 4), words(2, 0));
            assert_eq!(after(arm, 7, 4), words(2, 1));
            assert_eq!(after(arm, 7, 2), words(1, 0));
            assert_eq!(after(arm, 8, 2), words(1, 0));
            assert_eq!(after(arm, 9, 4), words(2, 0));
            assert_eq!(after(arm, 0, 5), Pass::Address);
        }
    }

    #[test]
    fn a_struct_on_the_stack_ends_the_use_of_registers_on_arm_alone() {
        let pair = (Mode::Value, record(4));
        let one = (Mode::Value, record(2));
        let mut params = vec![(Mode::Value, NUMBER); 5];
        params.extend([pair, one]);
        let args = passing(Convention::X86_64, &params, NUMBER).args;
        assert_eq!(args[5..], [Pass::Stack(16), words(1, 0)]);
        let mut params = vec![(Mode::Value, NUMBER); 7];
        params.extend([pair, pair]);
        let args = passing(Convention::Arm64, &params, NUMBER).args;
        // The second one skips nothing: no register is left.
        assert_eq!(args[7..], [words(2, 1), words(2, 0)]);
    }

    #[test]
    fn the_address_of_a_result_takes_an_argument_register_on_x86_alone() {
        let mut params = vec![(Mode::Value, NUMBER); 4];
        params.push((Mode::Value, record(4)));
        let of = |convention, result| passing(convention, &params, result);
        let x86 = of(Convention::X86_64, record(5));
        assert_eq!((x86.args[4], x86.result), (Pass::Stack(16), Pass::Address));
        assert_eq!(of(Convention::X86_64, record(4)).args[4], words(2, 0));
        params.splice(..0, [(Mode::Value, NUMBER); 2]);
        let arm = passing(Convention::Arm64, &params, record(5));
        assert_eq!((arm.args[6], arm.result), (words(2, 0), Pass::Address));
    }

    #[test]
    fn a_slice_is_two_arguments_and_a_borrow_one() {
        for convention in [
            Convention::X86_64,
            Convention::Arm64,
            Convention::AppleArm64,
        ] {
            let mut params = vec![(Mode::Shared, SLICE), (Mode::Mutable, record(6))];
            params.extend(vec![(Mode::Value, NUMBER); convention.registers() - 4]);
            params.push((Mode::Value, record(3)));
            let passing = passing(convention, &params, SLICE);
            assert_eq!(passing.args[..2], [Pass::Slice, Pass::Scalar]);
            // One register is left for its two words.
            let last = *passing.args.last().unwrap();
            let expected = match convention {
                Convention::X86_64 => Pass::Stack(12),
                Convention::Arm64 | Convention::AppleArm64 => words(2, 1),
            };
            assert_eq!((last, passing.result), (expected, Pass::Slice));
        }
    }
}
