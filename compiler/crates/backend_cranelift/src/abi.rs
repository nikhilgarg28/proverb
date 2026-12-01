use crate::layout::{Layout, align};
use cranelift_codegen::ir::{self, AbiParam, ArgumentPurpose, Signature, types};
use cranelift_codegen::isa::CallConv;
use proverb_codegen::Result;
use proverb_erase::{Function, Mode, Program, Type, TypeId};

pub(crate) fn scalar(p: &Program, t: TypeId) -> Option<ir::Type> {
    match p.types[t.0] {
        Type::U32 => Some(types::I32),
        Type::Bool | Type::Unit => Some(types::I8),
        Type::Pointer(_) => Some(types::I64),
        Type::Struct(_) | Type::Enum(_) => None,
    }
}
#[derive(Clone, Debug)]
pub(crate) enum Pass {
    Scalar(ir::Type),
    /// A private aggregate argument is a pointer to storage copied on entry.
    Pointer,
    /// SysV INTEGER eightbytes. All currently modelled runtime fields are integer class.
    Chunks(usize),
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
        let mut sig = Signature::new(CallConv::SystemV);
        let result = scalar(p, f.result).map_or(Pass::Pointer, Pass::Scalar);
        let sret = matches!(result, Pass::Pointer);
        if sret {
            sig.params.push(AbiParam::new(types::I64));
        } else if let Pass::Scalar(t) = result {
            sig.returns.push(AbiParam::new(t));
        }
        let args = f
            .params
            .iter()
            .map(|a| {
                if a.mode != Mode::Value {
                    Pass::Scalar(types::I64)
                } else {
                    scalar(p, f.locals[a.local.0].ty).map_or(Pass::Pointer, Pass::Scalar)
                }
            })
            .collect::<Vec<_>>();
        for a in &args {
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
    /// `unit_void` distinguishes extern C void from the internal C unit struct
    /// used by explicit trusted bindings such as the test-only ticket helpers.
    pub fn c(p: &Program, f: &Function, layouts: &[Layout], unit_void: bool) -> Result<Self> {
        let mut sig = Signature::new(CallConv::SystemV);
        let aggregate =
            |t: TypeId| scalar(p, t).is_none() || (!unit_void && p.types[t.0] == Type::Unit);
        let result = if unit_void && p.types[f.result.0] == Type::Unit {
            Pass::Void
        } else if aggregate(f.result) {
            let size = layouts[f.result.0].size;
            if size > 16 {
                Pass::Pointer
            } else {
                Pass::Chunks(size.div_ceil(8) as usize)
            }
        } else {
            Pass::Scalar(scalar(p, f.result).unwrap())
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
                _ => (),
            }
        }
        let mut args = Vec::new();
        for a in &f.params {
            let t = f.locals[a.local.0].ty;
            let pass = if a.mode != Mode::Value {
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
                Pass::Scalar(t) => {
                    sig.params.push(AbiParam::new(t).uext());
                    gprs = (gprs + 1).min(6);
                }
                Pass::Chunks(n) => {
                    sig.params.extend((0..n).map(|_| AbiParam::new(types::I64)));
                    gprs += n;
                }
                Pass::Stack(size) => sig.params.push(AbiParam::special(
                    types::I64,
                    ArgumentPurpose::StructArgument(size),
                )),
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
