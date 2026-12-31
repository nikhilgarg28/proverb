//! Narrow LLVM C API boundary, for LLVM 23 and 19. Each invocation owns its context, module and
//! target machine; only immutable function pointers and target registration are
//! shared. No LLVM objects escape this module.
use crate::{TargetCpu, host};
use libloading::Library;
use proverb_codegen::Result;
use std::{
    ffi::{CStr, CString, OsString, c_char, c_void},
    sync::OnceLock,
    time::Instant,
};
type Ptr = *mut c_void;
// Values from llvm-c/{Analysis,TargetMachine}.h, the same in LLVM 23 and 19.
const RETURN_STATUS: i32 = 2;
const PIC: i32 = 2;
const DEFAULT_CODE_MODEL: i32 = 0;
const OBJECT_FILE: i32 = 1;
macro_rules! api {
    ($($name:ident($($arg:ty),*) -> $ret:ty;)+) => {
        #[allow(non_snake_case)]
        struct Api { _library: Library, $($name: unsafe extern "C" fn($($arg),*) -> $ret,)+ }
        impl Api {
            unsafe fn load(library: Library) -> Result<Self> {
                // SAFETY: signatures are from the llvm-c headers of LLVM 23 and 19. The
                // library remains loaded for the lifetime of every pointer.
                unsafe { Ok(Self { $($name: *library.get(concat!(stringify!($name), "\0").as_bytes()).map_err(|e| e.to_string())?,)+ _library: library }) }
            }
        }
    }
}
api! {
    LLVMGetVersion(*mut u32, *mut u32, *mut u32) -> ();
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
/// The library of the Rust toolchain, for what cargo runs on macOS: cargo's
/// setting for the loader names its folder. The loader itself would also take a
/// file of that name from the working directory, which is no toolchain.
fn beside_rust() -> Option<OsString> {
    let folders = std::env::var_os("DYLD_FALLBACK_LIBRARY_PATH")?;
    std::env::split_paths(&folders)
        .map(|folder| folder.join("libLLVM.dylib"))
        .find(|path| path.is_absolute() && path.is_file())
        .map(Into::into)
}
/// The library the user names, or the newest supported one that is installed.
fn library() -> Result<Library> {
    let paths = match std::env::var_os("PROVERB_LLVM_LIBRARY") {
        Some(path) => vec![path],
        // The system's loader looks in no folder of Homebrew's.
        None if cfg!(target_os = "macos") => [
            "/opt/homebrew/opt/llvm@23/lib/libLLVM.dylib",
            "/opt/homebrew/opt/llvm/lib/libLLVM.dylib",
            "/opt/homebrew/opt/llvm@19/lib/libLLVM.dylib",
        ]
        .into_iter()
        .map(OsString::from)
        .chain(beside_rust())
        .collect(),
        None => vec!["libLLVM-23.so".into(), "libLLVM-19.so".into()],
    };
    let mut errors = vec![];
    for path in paths {
        // SAFETY: LLVM's own initializers are the only code this runs.
        match unsafe { Library::new(&path) } {
            Ok(library) => return Ok(library),
            Err(e) => errors.push(format!("{path:?}: {e}")),
        }
    }
    Err(format!(
        "cannot load LLVM 23 or 19 ({}); install {}, or set PROVERB_LLVM_LIBRARY to its shared library",
        errors.join("; "),
        match cfg!(target_os = "macos") {
            true => "Homebrew's llvm@23 or llvm@19",
            false => "libLLVM 23 or 19",
        }
    ))
}
impl Api {
    /// Makes one family of processors known to LLVM, which is built with those
    /// that whoever built it chose.
    ///
    /// # Safety
    /// As for any function of the library: nothing else may use it meanwhile.
    unsafe fn initialize(&self, family: &str) -> Result<()> {
        // The parser is for the inline assembly in `read_first`.
        for part in [
            "TargetInfo",
            "Target",
            "TargetMC",
            "AsmPrinter",
            "AsmParser",
        ] {
            let name = format!("LLVMInitialize{family}{part}\0");
            // SAFETY: every function of this name takes and gives nothing.
            unsafe {
                let initialize = (self._library)
                    .get::<unsafe extern "C" fn()>(name.as_bytes())
                    .map_err(|e| format!("this LLVM is built without {family}: {e}"))?;
                initialize();
            }
        }
        Ok(())
    }
    fn version(&self) -> [u32; 3] {
        let [mut major, mut minor, mut patch] = [0; 3];
        // SAFETY: LLVM writes one integer through each pointer.
        unsafe { (self.LLVMGetVersion)(&mut major, &mut minor, &mut patch) };
        [major, minor, patch]
    }
}
/// The major version of the LLVM that this process generates code with.
pub fn llvm_major() -> Result<u32> {
    Ok(api()?.version()[0])
}
fn api() -> Result<&'static Api> {
    static API: OnceLock<Api> = OnceLock::new();
    if let Some(found) = API.get() {
        return Ok(found);
    }
    // Not kept if it fails: somebody may install LLVM and try again.
    let load = || {
        // SAFETY: explicit toolchain dependency, never selected from source input.
        let a = unsafe { Api::load(library()?)? };
        unsafe {
            let [major, minor, patch] = a.version();
            if !matches!(major, 19 | 23) {
                return Err(format!(
                    "LLVM 23 or 19 is required; loaded {major}.{minor}.{patch}"
                ));
            }
            a.initialize(host()?.family)?;
        }
        Ok(a)
    };
    let api = load()?;
    Ok(API.get_or_init(|| api))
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
            let triple = CString::new(host()?.triple).map_err(|e| e.to_string())?;
            let mut target = std::ptr::null_mut();
            if (a.LLVMGetTargetFromTriple)(triple.as_ptr(), &mut target, &mut error) != 0 {
                return Err(message(a, error));
            }
            // A hypervisor can hide features that the named host CPU has, so
            // LLVM reports the two separately.
            let (cpu, features) = match cpu {
                TargetCpu::Native => (
                    message(a, (a.LLVMGetHostCPUName)()),
                    message(a, (a.LLVMGetHostCPUFeatures)()),
                ),
                named => (named.name().into(), String::new()),
            };
            let cpu = CString::new(cpu).map_err(|e| e.to_string())?;
            let features = CString::new(features).map_err(|e| e.to_string())?;
            machine = (a.LLVMCreateTargetMachine)(
                target,
                triple.as_ptr(),
                cpu.as_ptr(),
                features.as_ptr(),
                if optimize { 3 } else { 0 },
                PIC,
                DEFAULT_CODE_MODEL,
            );
            if machine.is_null() {
                return Err(format!(
                    "LLVM could not create the target machine for {triple:?}"
                ));
            }
            let layout = (a.LLVMCreateTargetDataLayout)(machine);
            let layout_string = (a.LLVMCopyStringRepOfTargetData)(layout);
            (a.LLVMSetDataLayout)(module, layout_string);
            (a.LLVMDisposeMessage)(layout_string);
            (a.LLVMDisposeTargetData)(layout);
            let verify_ms = started.elapsed().as_secs_f64() * 1000.0;
            let started = Instant::now();
            let options = (a.LLVMCreatePassBuilderOptions)();
            (a.LLVMPassBuilderOptionsSetVerifyEach)(
                options,
                if cfg!(debug_assertions) { 1 } else { 0 },
            );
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
            let triple = crate::host().unwrap().triple;
            let good = super::compile(
                &format!("target triple = \"{triple}\"\ndefine i32 @good() {{ ret i32 42 }}"),
                optimize,
                true,
                Default::default(),
            )
            .unwrap();
            let magic: &[u8] = match cfg!(target_os = "macos") {
                true => &0xfeed_facf_u32.to_le_bytes(),
                false => b"\x7fELF",
            };
            assert!(good.object.starts_with(magic));
        }
    }
}
