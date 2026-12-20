//! Narrow LLVM 19 and 23 C API boundary. Each invocation owns its context, module and
//! target machine; only immutable function pointers and target registration are
//! shared. No LLVM objects escape this module.
use super::TargetCpu;
use libloading::Library;
use proverb_codegen::Result;
use std::{
    ffi::{CStr, CString, c_char, c_void},
    sync::OnceLock,
    time::Instant,
};
type Ptr = *mut c_void;
// Values from the LLVM 19 and 23 llvm-c/{Analysis,TargetMachine}.h.
const RETURN_STATUS: i32 = 2;
const PIC: i32 = 2;
const DEFAULT_CODE_MODEL: i32 = 0;
const OBJECT_FILE: i32 = 1;
macro_rules! api {
    ($($name:ident($($arg:ty),*) -> $ret:ty;)+) => {
        #[allow(non_snake_case)]
        struct Api { _library: Library, major: u32, $($name: unsafe extern "C" fn($($arg),*) -> $ret,)+ }
        impl Api {
            unsafe fn load(library: Library, major: u32) -> Result<Self> {
                // SAFETY: signatures are from the LLVM 19 and 23 llvm-c headers. The
                // library remains loaded for the lifetime of every pointer.
                unsafe { Ok(Self { $($name: *library.get(concat!(stringify!($name), "\0").as_bytes()).map_err(|e| e.to_string())?,)+ _library: library, major }) }
            }
        }
    }
}
api! {
    LLVMInitializeX86TargetInfo() -> ();
    LLVMInitializeX86Target() -> ();
    LLVMInitializeX86TargetMC() -> ();
    LLVMInitializeX86AsmPrinter() -> ();
    LLVMContextCreate() -> Ptr;
    LLVMContextDispose(Ptr) -> ();
    LLVMCreateMemoryBufferWithMemoryRangeCopy(*const c_char, usize, *const c_char) -> Ptr;
    LLVMParseIRInContext(Ptr, Ptr, *mut Ptr, *mut *mut c_char) -> i32;
    LLVMDisposeModule(Ptr) -> ();
    LLVMDisposeMessage(*mut c_char) -> ();
    LLVMVerifyModule(Ptr, i32, *mut *mut c_char) -> i32;
    LLVMGetTargetFromTriple(*const c_char, *mut Ptr, *mut *mut c_char) -> i32;
    LLVMGetHostCPUName() -> *mut c_char;
    LLVMGetHostCPUFeatures() -> *mut c_char;
    LLVMGetFirstFunction(Ptr) -> Ptr;
    LLVMGetNextFunction(Ptr) -> Ptr;
    LLVMIsDeclaration(Ptr) -> i32;
    LLVMAddTargetDependentFunctionAttr(Ptr, *const c_char, *const c_char) -> ();
    LLVMCreateTargetMachine(Ptr, *const c_char, *const c_char, *const c_char, i32, i32, i32) -> Ptr;
    LLVMDisposeTargetMachine(Ptr) -> ();
    LLVMCreateTargetDataLayout(Ptr) -> Ptr;
    LLVMCopyStringRepOfTargetData(Ptr) -> *mut c_char;
    LLVMDisposeTargetData(Ptr) -> ();
    LLVMSetDataLayout(Ptr, *const c_char) -> ();
    LLVMCreatePassBuilderOptions() -> Ptr;
    LLVMPassBuilderOptionsSetVerifyEach(Ptr, i32) -> ();
    LLVMRunPasses(Ptr, *const c_char, Ptr, Ptr) -> Ptr;
    LLVMDisposePassBuilderOptions(Ptr) -> ();
    LLVMGetErrorMessage(Ptr) -> *mut c_char;
    LLVMDisposeErrorMessage(*mut c_char) -> ();
    LLVMTargetMachineEmitToMemoryBuffer(Ptr, Ptr, i32, *mut *mut c_char, *mut Ptr) -> i32;
    LLVMGetBufferStart(Ptr) -> *const c_char;
    LLVMGetBufferSize(Ptr) -> usize;
    LLVMDisposeMemoryBuffer(Ptr) -> ();
    LLVMPrintModuleToString(Ptr) -> *mut c_char;
}
fn api() -> Result<&'static Api> {
    static API: OnceLock<Result<Api>> = OnceLock::new();
    API.get_or_init(|| {
        let path = std::env::var_os("PROVERB_LLVM_LIBRARY")
            .unwrap_or_else(|| "libLLVM-23.so".into());
        // SAFETY: explicit toolchain dependency, never selected from source input.
        // Check the version before loading the rest of the C API.
        unsafe {
            let library = Library::new(&path).map_err(|e| {
                format!("cannot load LLVM 23 or 19 ({path:?}): {e}; install libLLVM 23 or set PROVERB_LLVM_LIBRARY to its shared library")
            })?;
            let version = library
                .get::<unsafe extern "C" fn(*mut u32, *mut u32, *mut u32)>(b"LLVMGetVersion\0")
                .map_err(|e| format!("cannot read the LLVM version from {path:?}: {e}"))?;
            let (mut major, mut minor, mut patch) = (0, 0, 0);
            version(&mut major, &mut minor, &mut patch);
            if !matches!(major, 19 | 23) {
                return Err(format!("LLVM 19 or 23 is required. Loaded {major}.{minor}.{patch}"));
            }
            let a = Api::load(library, major)?;
            (a.LLVMInitializeX86TargetInfo)();
            (a.LLVMInitializeX86Target)();
            (a.LLVMInitializeX86TargetMC)();
            (a.LLVMInitializeX86AsmPrinter)();
            Ok(a)
        }
    }).as_ref().map_err(Clone::clone)
}
/// The version of the library used for code generation in this process.
pub fn llvm_major_version() -> Result<u32> {
    Ok(api()?.major)
}

unsafe fn message(a: &Api, p: *mut c_char) -> String {
    if p.is_null() {
        return String::new();
    }
    unsafe {
        let s = CStr::from_ptr(p).to_string_lossy().into_owned();
        (a.LLVMDisposeMessage)(p);
        s
    }
}
pub(crate) struct Compiled {
    pub object: Vec<u8>,
    pub ir: Option<String>,
    pub verify_ms: f64,
    pub optimize_ms: f64,
    pub object_ms: f64,
}
pub(crate) fn compile(ir: &str, optimize: bool, retain: bool, cpu: TargetCpu) -> Result<Compiled> {
    let started = Instant::now();
    let a = api()?;
    // SAFETY: buffers/strings remain alive for calls; LLVM consumes the parse
    // buffer. All other owned handles are disposed, on success and error.
    unsafe {
        let context = (a.LLVMContextCreate)();
        let mut module = std::ptr::null_mut();
        let mut machine = std::ptr::null_mut();
        let result = (|| {
            let buffer = (a.LLVMCreateMemoryBufferWithMemoryRangeCopy)(
                ir.as_ptr().cast(),
                ir.len(),
                c"proverb".as_ptr(),
            );
            let mut error = std::ptr::null_mut();
            if (a.LLVMParseIRInContext)(context, buffer, &mut module, &mut error) != 0 {
                return Err(format!(
                    "compiler bug: LLVM parse failed: {}",
                    message(a, error)
                ));
            }
            if (a.LLVMVerifyModule)(module, RETURN_STATUS, &mut error) != 0 {
                return Err(format!(
                    "compiler bug: LLVM verification failed: {}",
                    message(a, error)
                ));
            }
            // Verification may allocate an empty diagnostic on success too.
            message(a, error);
            error = std::ptr::null_mut();
            let triple = c"x86_64-unknown-linux-gnu";
            let mut target = std::ptr::null_mut();
            if (a.LLVMGetTargetFromTriple)(triple.as_ptr(), &mut target, &mut error) != 0 {
                return Err(message(a, error));
            }
            let (name, features) = match cpu {
                TargetCpu::X86_64 => (c"x86-64".to_owned(), CString::default()),
                TargetCpu::V2 => (c"x86-64-v2".to_owned(), CString::default()),
                TargetCpu::V3 => (c"x86-64-v3".to_owned(), CString::default()),
                TargetCpu::V4 => (c"x86-64-v4".to_owned(), CString::default()),
                TargetCpu::Native => {
                    let name = message(a, (a.LLVMGetHostCPUName)());
                    let features = message(a, (a.LLVMGetHostCPUFeatures)());
                    if name.is_empty() || features.is_empty() {
                        return Err("LLVM could not determine the host CPU and features".into());
                    }
                    (
                        CString::new(name).map_err(|e| e.to_string())?,
                        CString::new(features).map_err(|e| e.to_string())?,
                    )
                }
            };
            // Keep the same subtarget when the emitted IR is compiled separately.
            if cpu != TargetCpu::X86_64 {
                let mut f = (a.LLVMGetFirstFunction)(module);
                while !f.is_null() {
                    if (a.LLVMIsDeclaration)(f) == 0 {
                        (a.LLVMAddTargetDependentFunctionAttr)(
                            f,
                            c"target-cpu".as_ptr(),
                            name.as_ptr(),
                        );
                        if !features.as_bytes().is_empty() {
                            (a.LLVMAddTargetDependentFunctionAttr)(
                                f,
                                c"target-features".as_ptr(),
                                features.as_ptr(),
                            );
                        }
                    }
                    f = (a.LLVMGetNextFunction)(f);
                }
            }
            machine = (a.LLVMCreateTargetMachine)(
                target,
                triple.as_ptr(),
                name.as_ptr(),
                features.as_ptr(),
                if optimize { 3 } else { 0 },
                PIC,
                DEFAULT_CODE_MODEL,
            );
            if machine.is_null() {
                return Err("LLVM could not create the x86-64 target machine".into());
            }
            let layout = (a.LLVMCreateTargetDataLayout)(machine);
            let layout_string = (a.LLVMCopyStringRepOfTargetData)(layout);
            (a.LLVMSetDataLayout)(module, layout_string);
            (a.LLVMDisposeMessage)(layout_string);
            (a.LLVMDisposeTargetData)(layout);
            let verify_ms = started.elapsed().as_secs_f64() * 1000.0;
            let started = Instant::now();
            let options = (a.LLVMCreatePassBuilderOptions)();
            (a.LLVMPassBuilderOptionsSetVerifyEach)(options, 1);
            let pipeline = if optimize {
                c"default<O3>"
            } else {
                c"default<O0>"
            };
            let failure = (a.LLVMRunPasses)(module, pipeline.as_ptr(), machine, options);
            (a.LLVMDisposePassBuilderOptions)(options);
            if !failure.is_null() {
                let msg = (a.LLVMGetErrorMessage)(failure);
                let text = CStr::from_ptr(msg).to_string_lossy().into_owned();
                (a.LLVMDisposeErrorMessage)(msg);
                return Err(format!("compiler bug: LLVM optimization failed: {text}"));
            }
            error = std::ptr::null_mut();
            if (a.LLVMVerifyModule)(module, RETURN_STATUS, &mut error) != 0 {
                return Err(format!(
                    "compiler bug: optimized LLVM verification failed: {}",
                    message(a, error)
                ));
            }
            message(a, error);
            error = std::ptr::null_mut();
            let optimize_ms = started.elapsed().as_secs_f64() * 1000.0;
            let retained = if retain {
                Some(message(a, (a.LLVMPrintModuleToString)(module)))
            } else {
                None
            };
            let started = Instant::now();
            let mut object = std::ptr::null_mut();
            if (a.LLVMTargetMachineEmitToMemoryBuffer)(
                machine,
                module,
                OBJECT_FILE,
                &mut error,
                &mut object,
            ) != 0
            {
                return Err(message(a, error));
            }
            let bytes = std::slice::from_raw_parts(
                (a.LLVMGetBufferStart)(object).cast::<u8>(),
                (a.LLVMGetBufferSize)(object),
            )
            .to_vec();
            (a.LLVMDisposeMemoryBuffer)(object);
            Ok(Compiled {
                object: bytes,
                ir: retained,
                verify_ms,
                optimize_ms,
                object_ms: started.elapsed().as_secs_f64() * 1000.0,
            })
        })();
        if !machine.is_null() {
            (a.LLVMDisposeTargetMachine)(machine);
        }
        if !module.is_null() {
            (a.LLVMDisposeModule)(module);
        }
        (a.LLVMContextDispose)(context);
        result
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn llvm_rejects_malformed_ir_without_aborting_the_compiler() {
        for optimize in [false, true] {
            let error = super::compile(
                "define i32 @bad() { ret void }",
                optimize,
                false,
                Default::default(),
            )
            .err()
            .unwrap();
            assert!(
                error.starts_with("compiler bug: LLVM parse failed:"),
                "{error}"
            );
            let error = super::compile("define i32 @bad(i1 %c) { entry: br i1 %c, label %a, label %b a: %x = add i32 1, 2 br label %b b: ret i32 %x }", optimize, false, Default::default()).err().unwrap();
            assert!(
                error.starts_with("compiler bug: LLVM verification failed:"),
                "{error}"
            );
            let good = super::compile(
                "target triple = \"x86_64-unknown-linux-gnu\"\ndefine i32 @good() { ret i32 42 }",
                optimize,
                true,
                Default::default(),
            )
            .unwrap();
            assert!(good.object.starts_with(b"\x7fELF"));
        }
    }
}
