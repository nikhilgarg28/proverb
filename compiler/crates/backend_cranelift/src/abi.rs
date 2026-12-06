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
    fn apple_c(p: &Program, f: &Function, layouts: &[Layout]) -> Result<Self> {
        let promote = |param: AbiParam, ty: TypeId, mode: Mode| {
            if matches!(param.value_type, types::I8 | types::I16) {
                if mode == Mode::Value
                    && matches!(p.types[ty.0], Type::Integer { signed: true, .. })
                {
                    return param.sext();
                }
                return param.uext();
            }
            param
        };
        let supported_value = |t: TypeId| {
            p.zero_sized(t)
                || (scalar(p, t).is_some_and(|ty| ty != types::I128)
                    && !matches!(p.types[t.0], Type::Float(_)))
        };
        // The test runner's two-u32 report is an ordinary integer struct
        // returned in x0. Leave aggregate arguments, larger results and
        // homogeneous float aggregates to the C backend.
        let small_integer_result = matches!(p.types[f.result.0], Type::Struct(i)
            if (1..=8).contains(&layouts[f.result.0].size)
                && p.structs[i].fields.iter().all(|field| supported_value(field.ty)));
        if (!supported_value(f.result) && !small_integer_result)
            || f.params
                .iter()
                .any(|a| a.mode == Mode::Value && !supported_value(f.locals[a.local.0].ty))
        {
            return Err("this value is outside the Apple Silicon Cranelift C ABI fragment; use the C backend for this boundary".into());
        }
        let mut abi = Self::internal(p, f);
        abi.sig.call_conv = CallConv::AppleAarch64;
        if small_integer_result {
            abi.sig.params.remove(0);
            abi.sig.returns.push(AbiParam::new(types::I64));
            abi.result = Pass::Chunks(1);
            abi.sret = false;
        }
        let params = f
            .params
            .iter()
            .filter(|a| !p.zero_sized(f.locals[a.local.0].ty));
        for (param, arg) in abi.sig.params.iter_mut().zip(params) {
            *param = promote(*param, f.locals[arg.local.0].ty, arg.mode);
        }
        if !small_integer_result && let Some(result) = abi.sig.returns.first_mut() {
            *result = promote(*result, f.result, Mode::Value);
        }
        Ok(abi)
    }

    /// Linux x86-64 SysV ABI for the integer-only current fragment. Large
    /// aggregates and aggregates which cannot fit wholly in available GPRs go
    /// on the stack; rolling back register assignment preserves later scalars.
    /// Zero-sized values have no ABI payload, including explicit trusted bindings.
    pub fn c(p: &Program, f: &Function, layouts: &[Layout], convention: CallConv) -> Result<Self> {
        if convention == CallConv::AppleAarch64 {
            return Self::apple_c(p, f, layouts);
        }
        if convention != CallConv::SystemV {
            return Err(format!(
                "unsupported Cranelift C calling convention {convention}"
            ));
        }
        let mut sig = Signature::new(CallConv::SystemV);
        let aggregate = |t: TypeId| scalar(p, t).is_none();
        let result = if p.zero_sized(f.result) {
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
            let pass = if p.zero_sized(t) {
                Pass::Void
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
                Pass::Scalar(t) => {
                    let param = AbiParam::new(t);
                    let signed = matches!(
                        p.types[f.locals[a.local.0].ty.0],
                        Type::Integer { signed: true, .. }
                    ) && a.mode == Mode::Value;
                    sig.params
                        .push(if signed { param.sext() } else { param.uext() });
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
