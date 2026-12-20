//! Per-job LLVM context and target machine. No shared mutable LLVM IR.
use anyhow::{Result, bail, ensure};
use llvm_sys::{analysis::*, core::*, ir_reader::*, prelude::*, target_machine::*};
use std::{
    ffi::{CStr, c_char},
    ptr::null_mut,
};
// The optional demo compiler calls LLVM directly to emit objects.
#[link(name = "LLVM-19")]
unsafe extern "C" {}

struct Builder {
    context: LLVMContextRef,
    module: LLVMModuleRef,
    machine: LLVMTargetMachineRef,
}
impl Drop for Builder {
    fn drop(&mut self) {
        unsafe {
            if !self.machine.is_null() {
                LLVMDisposeTargetMachine(self.machine);
            }
            if !self.module.is_null() {
                LLVMDisposeModule(self.module);
            }
            LLVMContextDispose(self.context);
        }
    }
}
fn check(status: i32, msg: *mut c_char) -> Result<()> {
    if !msg.is_null() {
        unsafe {
            let detail = CStr::from_ptr(msg).to_string_lossy().into_owned();
            LLVMDisposeMessage(msg);
            if status != 0 {
                bail!("LLVM: {detail}")
            }
        }
    }
    ensure!(status == 0, "LLVM failed");
    Ok(())
}
pub fn object(text: &str) -> Result<Vec<u8>> {
    crate::orc::initialize()?;
    unsafe {
        let mut b = Builder {
            context: LLVMContextCreate(),
            module: null_mut(),
            machine: null_mut(),
        };
        let triple = c"x86_64-unknown-linux-gnu".as_ptr();
        let mut target = null_mut();
        let mut msg = null_mut();
        check(LLVMGetTargetFromTriple(triple, &mut target, &mut msg), msg)?;
        b.machine = LLVMCreateTargetMachine(
            target,
            triple,
            c"x86-64".as_ptr(),
            c"".as_ptr(),
            LLVMCodeGenOptLevel::LLVMCodeGenLevelNone,
            LLVMRelocMode::LLVMRelocPIC,
            LLVMCodeModel::LLVMCodeModelSmall,
        );
        ensure!(!b.machine.is_null(), "LLVM target machine unavailable");
        let input = LLVMCreateMemoryBufferWithMemoryRangeCopy(
            text.as_ptr().cast(),
            text.len(),
            c"demo.ll".as_ptr(),
        );
        msg = null_mut();
        // The IR reader consumes its input buffer.
        check(
            LLVMParseIRInContext(b.context, input, &mut b.module, &mut msg),
            msg,
        )?;
        LLVMSetTarget(b.module, triple);
        let layout = LLVMCreateTargetDataLayout(b.machine);
        llvm_sys::target::LLVMSetModuleDataLayout(b.module, layout);
        llvm_sys::target::LLVMDisposeTargetData(layout);
        msg = null_mut();
        check(
            LLVMVerifyModule(
                b.module,
                LLVMVerifierFailureAction::LLVMReturnStatusAction,
                &mut msg,
            ),
            msg,
        )?;
        let mut output = null_mut();
        msg = null_mut();
        check(
            LLVMTargetMachineEmitToMemoryBuffer(
                b.machine,
                b.module,
                LLVMCodeGenFileType::LLVMObjectFile,
                &mut msg,
                &mut output,
            ),
            msg,
        )?;
        let bytes = std::slice::from_raw_parts(
            LLVMGetBufferStart(output).cast(),
            LLVMGetBufferSize(output),
        )
        .to_vec();
        LLVMDisposeMemoryBuffer(output);
        Ok(bytes)
    }
}

use super::Op;
use crate::{Codegen, Function, hash, valid_name};
use std::collections::BTreeSet;
pub struct Llvm;
impl Codegen for Llvm {
    fn identity(&self) -> &str {
        static ID: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        ID.get_or_init(|| {
            let (mut major, mut minor, mut patch) = (0, 0, 0);
            unsafe {
                llvm_sys::core::LLVMGetVersion(&mut major, &mut minor, &mut patch);
            }
            let digest = hash(&[
                include_bytes!("llvm.rs"),
                include_bytes!("../../Cargo.lock"),
            ]);
            format!(
                "demo-lowering-v1/{}/llvm{major}.{minor}.{patch}/pic/x86-64/generic/O0",
                blake3::Hash::from_bytes(digest)
            )
        })
    }
    fn emit(&self, f: &Function, ir: &[u8]) -> Result<Vec<u8>> {
        use std::fmt::Write;
        let ops: Vec<Op> = serde_json::from_slice(ir)?;
        let mut text = format!("define i64 @{}(i64 %x0) {{\n", f.body());
        let mut imports = BTreeSet::new();
        for (i, op) in ops.iter().enumerate() {
            let j = i + 1;
            match op {
                Op::Add(x) => writeln!(text, "%x{j} = add i64 %x{i}, {x}")?,
                Op::Mul(x) => writeln!(text, "%x{j} = mul i64 %x{i}, {x}")?,
                Op::Call(name) => {
                    ensure!(valid_name(name), "bad IR");
                    imports.insert(name);
                    writeln!(text, "%x{j} = call i64 @jitter_call_{name}(i64 %x{i})")?;
                }
                Op::IfZero(a, b) => {
                    ensure!(valid_name(a) && valid_name(b), "bad IR");
                    imports.extend([a, b]);
                    writeln!(text, "%z{i} = icmp eq i64 %x{i}, 0")?;
                    writeln!(
                        text,
                        "%p{i} = select i1 %z{i}, ptr @jitter_call_{a}, ptr @jitter_call_{b}"
                    )?;
                    writeln!(text, "%x{j} = call i64 %p{i}(i64 %x{i})")?;
                }
            }
        }
        writeln!(text, "ret i64 %x{}\n}}", ops.len())?;
        for name in imports {
            writeln!(text, "declare i64 @jitter_call_{name}(i64)")?;
        }
        object(&text)
    }
}
