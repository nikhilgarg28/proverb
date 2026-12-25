use crate::layout::{Layout, align};
use cranelift_codegen::ir::{self, AbiParam, ArgumentPurpose, Signature, types};
use cranelift_codegen::isa::CallConv;
use proverb_codegen::Result;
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
        Type::Pointer(_) | Type::FnPtr(..) => Some(types::I64),
        Type::Unit | Type::Struct(_) | Type::Enum(_) | Type::Array(..) | Type::Slice(_) => None,
    }
}
#[derive(Clone, Debug)]
pub(crate) enum Pass {
    Scalar(ir::Type),
    /// A private aggregate argument is a pointer to storage copied on entry.
    Pointer,
    /// SysV INTEGER eightbytes. All currently modelled runtime fields are integer class.
    Chunks(usize),
    /// A borrowed slice in C: the address of its elements, then its length as
    /// a `size_t`. Two arguments (`foreign.borrow`), or a struct as the result
    /// (`foreign.borrow.result`).
    ForeignSlice,
    Stack(u32),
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
        let mut sig = Signature::new(CallConv::SystemV);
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
    /// Linux x86-64 SysV ABI for the integer-only current fragment. Large
    /// aggregates and aggregates which cannot fit wholly in available GPRs go
    /// on the stack; rolling back register assignment preserves later scalars.
    /// Zero-sized values have no ABI payload, including explicit trusted bindings.
    /// A parameter or result is passed as the value C sees for it
    /// (`Program::c_value`).
    pub fn c(p: &Program, f: &Function, layouts: &[Layout]) -> Result<Self> {
        let mut sig = Signature::new(CallConv::SystemV);
        let aggregate = |t: TypeId| scalar(p, t).is_none();
        let (_, ret) = p.c_value(f.result);
        let result = if p.zero_sized(ret) {
            Pass::Void
        } else if matches!(p.types[ret.0], Type::Slice(_)) {
            Pass::ForeignSlice
        } else if aggregate(ret) {
            let size = layouts[ret.0].size;
            if size > 16 {
                Pass::Pointer
            } else {
                Pass::Chunks(size.div_ceil(8) as usize)
            }
        } else {
            Pass::Scalar(scalar(p, ret).unwrap())
        };
        let sret = matches!(result, Pass::Pointer);
        let mut gprs = usize::from(sret);
        if sret {
            sig.params
                .push(AbiParam::special(types::I64, ArgumentPurpose::StructReturn));
            // Cranelift returns this address in RAX implicitly for StructReturn;
            // the CLIF signature itself must have no explicit results.
        } else {
            match result {
                Pass::Scalar(t) => sig.returns.push(AbiParam::new(t)),
                Pass::Chunks(n) => sig
                    .returns
                    .extend((0..n).map(|_| AbiParam::new(types::I64))),
                Pass::ForeignSlice => sig.returns.extend([AbiParam::new(types::I64); 2]),
                _ => (),
            }
        }
        let mut args = Vec::new();
        for a in &f.params {
            let t = f.locals[a.local.0].ty;
            let t = match a.mode {
                Mode::Value => p.c_value(t).1,
                _ => t,
            };
            // where C is the caller, a borrow is an address even if the type
            // has no bytes (`foreign.borrow`)
            let lent = f.body.is_some() && a.mode != Mode::Value;
            let pass = if p.zero_sized(t) && !lent {
                Pass::Void
            } else if a.mode != Mode::Value && matches!(p.types[t.0], Type::Slice(_)) {
                Pass::ForeignSlice
            } else if a.mode != Mode::Value {
                Pass::Scalar(types::I64)
            } else if aggregate(t) {
                let size = layouts[t.0].size;
                let n = size.div_ceil(8) as usize;
                if size <= 16 && gprs + n <= 6 {
                    Pass::Chunks(n)
                } else {
                    Pass::Stack(align(size, 8)?)
                }
            } else {
                Pass::Scalar(scalar(p, t).unwrap())
            };
            match pass {
                Pass::Scalar(c) => {
                    let param = AbiParam::new(c);
                    let signed = matches!(p.types[t.0], Type::Integer { signed: true, .. })
                        && a.mode == Mode::Value;
                    // A full register has nothing to extend, and a symbol
                    // the runtime calls too has one signature.
                    sig.params.push(if c.bits() >= 64 {
                        param
                    } else if signed {
                        param.sext()
                    } else {
                        param.uext()
                    });
                    gprs = (gprs + 1).min(6);
                }
                Pass::Chunks(n) => {
                    sig.params.extend((0..n).map(|_| AbiParam::new(types::I64)));
                    gprs += n;
                }
                Pass::ForeignSlice => {
                    sig.params.extend([AbiParam::new(types::I64); 2]);
                    gprs = (gprs + 2).min(6);
                }
                Pass::Stack(size) => sig.params.push(AbiParam::special(
                    types::I64,
                    ArgumentPurpose::StructArgument(size),
                )),
                Pass::Void => (),
                _ => unreachable!(),
            }
            args.push(pass);
        }
        Ok(Self {
            sig,
            args,
            result,
            sret,
        })
    }
}
