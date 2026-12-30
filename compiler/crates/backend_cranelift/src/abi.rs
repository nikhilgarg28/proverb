use crate::layout::{Layout, align};
use cranelift_codegen::ir::{self, AbiParam, ArgumentPurpose, Signature, types};
use cranelift_codegen::isa::CallConv;
use proverb_codegen::Result;
use proverb_codegen::c_call::{self, Convention, Passing};
use proverb_erase::{Function, Mode, Program, Type, TypeId};

pub(crate) fn scalar(p: &Program, t: TypeId) -> Option<ir::Type> {
    match p.types[t.0] {
        Type::U32 | Type::Char => Some(types::I32),
        Type::Integer { bits, .. } => Some(match bits {
            8 => types::I8,
            16 => types::I16,
            32 => types::I32,
            64 => types::I64,
            128 => types::I128,
            _ => unreachable!(),
        }),
        Type::Float(32) => Some(types::I32),
        Type::Float(64) => Some(types::I64),
        Type::Float(_) => unreachable!("verified float width"),
        Type::Bool => Some(types::I8),
        Type::Pointer(_) | Type::FnPtr(..) | Type::ForeignFn => Some(types::I64),
        Type::Unit | Type::Struct(_) | Type::Enum(_) | Type::Array(..) | Type::Slice(_) => None,
    }
}
#[derive(Clone, Debug)]
pub(crate) enum Pass {
    Scalar(ir::Type),
    /// A private aggregate argument is a pointer to storage copied on entry.
    Pointer,
    /// In C, the address of a copy that the callee may write to.
    Copy,
    /// A small struct in C, as words of 8 bytes behind registers that stay
    /// unused (`c_call::Pass::Words`).
    Chunks {
        count: usize,
        skipped: usize,
    },
    /// A borrowed slice in C: the address of its elements, then its length as
    /// a `size_t`. Two arguments (`foreign.borrow`), or a struct as the result
    /// (`foreign.borrow.result`).
    ForeignSlice,
    /// In C, a copy on the stack.
    Stack,
    Void,
}
#[derive(Clone, Debug)]
pub(crate) struct Abi {
    pub sig: Signature,
    pub args: Vec<Pass>,
    pub result: Pass,
    pub sret: bool,
}
impl Abi {
    pub fn internal(p: &Program, f: &Function) -> Self {
        Self::signature(
            p,
            f.params.iter().map(|a| (a.mode, f.locals[a.local.0].ty)),
            f.result,
        )
    }
    pub fn signature(
        p: &Program,
        params: impl IntoIterator<Item = (Mode, TypeId)>,
        ret: TypeId,
    ) -> Self {
        let mut sig = Signature::new(call_conv());
        let result = if p.zero_sized(ret) {
            Pass::Void
        } else {
            scalar(p, ret).map_or(Pass::Pointer, Pass::Scalar)
        };
        let sret = matches!(result, Pass::Pointer);
        if sret {
            sig.params.push(AbiParam::new(types::I64));
        } else if let Pass::Scalar(t) = result {
            sig.returns.push(AbiParam::new(t));
        }
        let args = params
            .into_iter()
            .map(|(mode, ty)| {
                if p.zero_sized(ty) {
                    Pass::Void
                } else if mode != Mode::Value {
                    Pass::Scalar(types::I64)
                } else {
                    scalar(p, ty).map_or(Pass::Pointer, Pass::Scalar)
                }
            })
            .collect::<Vec<_>>();
        for a in &args {
            if matches!(a, Pass::Void) {
                continue;
            }
            sig.params.push(AbiParam::new(match a {
                Pass::Scalar(t) => *t,
                _ => types::I64,
            }));
        }
        Self {
            sig,
            args,
            result,
            sret,
        }
    }
    /// How C calls `f`, or `f` calls C, on this machine ([`Passing`]). A
    /// parameter or result is passed as the value C sees for it
    /// (`Program::c_value`).
    pub fn c(p: &Program, f: &Function, layouts: &[Layout]) -> Result<Self> {
        let convention = Convention::host().ok_or(crate::UNSUPPORTED)?;
        let mut sig = Signature::new(call_conv());
        let passing = Passing::new(convention, p, layouts, f);
        let word = AbiParam::new(types::I64);
        let ret = p.c_value(f.result).1;
        let result = match passing.result {
            c_call::Pass::Void => Pass::Void,
            c_call::Pass::Scalar => Pass::Scalar(scalar(p, ret).expect("a scalar")),
            c_call::Pass::Slice => Pass::ForeignSlice,
            c_call::Pass::Words { count, skipped } => Pass::Chunks { count, skipped },
            c_call::Pass::Address => Pass::Pointer,
            c_call::Pass::Stack(_) => unreachable!("a result on the stack"),
        };
        let sret = matches!(result, Pass::Pointer);
        match result {
            // Cranelift puts this address where the convention wants it, and
            // returns it in RAX on x86-64. The CLIF signature itself must have
            // no explicit results.
            Pass::Pointer => {
                (sig.params).push(AbiParam::special(types::I64, ArgumentPurpose::StructReturn))
            }
            Pass::Scalar(t) if convention.extends_results() => {
                sig.returns.push(extended(p, ret, t, 32));
            }
            Pass::Scalar(t) => sig.returns.push(AbiParam::new(t)),
            Pass::Chunks { count, .. } => sig.returns.extend(vec![word; count]),
            Pass::ForeignSlice => sig.returns.extend([word; 2]),
            Pass::Void | Pass::Copy | Pass::Stack => (),
        }
        let mut args = Vec::new();
        for (a, pass) in f.c_params().iter().zip(passing.args) {
            let t = c_call::seen(p, a.mode, f.locals[a.local.0].ty);
            args.push(match pass {
                c_call::Pass::Void => Pass::Void,
                c_call::Pass::Scalar if a.mode == Mode::Value => {
                    let c = scalar(p, t).expect("a scalar");
                    // A full register has nothing to extend, and a symbol
                    // the runtime calls too has one signature.
                    sig.params.push(extended(p, t, c, 64));
                    Pass::Scalar(c)
                }
                c_call::Pass::Scalar => {
                    sig.params.push(word);
                    Pass::Scalar(types::I64)
                }
                c_call::Pass::Slice => {
                    sig.params.extend([word; 2]);
                    Pass::ForeignSlice
                }
                c_call::Pass::Words { count, skipped } => {
                    sig.params.extend(vec![word; skipped + count]);
                    Pass::Chunks { count, skipped }
                }
                c_call::Pass::Stack(size) => {
                    let purpose = ArgumentPurpose::StructArgument(align(size, 8)?);
                    sig.params.push(AbiParam::special(types::I64, purpose));
                    Pass::Stack
                }
                c_call::Pass::Address => {
                    sig.params.push(word);
                    Pass::Copy
                }
            });
        }
        Ok(Self {
            sig,
            args,
            result,
            sret,
        })
    }
}
/// How functions call each other on this machine, C's and the program's own.
pub(crate) fn call_conv() -> CallConv {
    match Convention::host() {
        Some(Convention::AppleArm64) => CallConv::AppleAarch64,
        Some(Convention::X86_64 | Convention::Arm64) | None => CallConv::SystemV,
    }
}
/// A parameter or result of the type `t`, which its giver extends as its sign
/// says where it has fewer than `bits` bits.
fn extended(p: &Program, t: TypeId, scalar: ir::Type, bits: u32) -> AbiParam {
    let param = AbiParam::new(scalar);
    if scalar.bits() >= bits {
        param
    } else if matches!(p.types[t.0], Type::Integer { signed: true, .. }) {
        param.sext()
    } else {
        param.uext()
    }
}
