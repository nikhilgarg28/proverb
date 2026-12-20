//! Load LLVM once in the process that actually constructs an ORC engine.
//! All symbol lookups precede target registration and callback installation.
use anyhow::{Context, Result, ensure};
use libloading::Library;
use llvm_sys::{
    core::*,
    error::*,
    orc2::{lljit::*, *},
    prelude::*,
    target::*,
};
use std::sync::OnceLock;

static API: OnceLock<Result<Api, String>> = OnceLock::new();

pub(crate) fn initialize() -> Result<()> {
    API.get_or_init(|| load().map_err(|e| format!("{e:#}")))
        .as_ref()
        .map(|_| ())
        .map_err(|e| anyhow::anyhow!("{e}"))
}

// Only reachable from an initialized engine or one of its callbacks.
pub(super) fn api() -> &'static Api {
    API.get()
        .and_then(|result| result.as_ref().ok())
        .expect("ORC initialized")
}

fn load() -> Result<Api> {
    // The demo emits objects with directly linked LLVM. Its target
    // registry must be the same one that we initialize below.
    // SAFETY: Use an LLVM 19 library exporting the checked ORC C
    // bindings. The process-wide API owns it for all engine lifetimes.
    let library = unsafe {
        let system = || Library::new("libLLVM.so.19.1").or_else(|_| Library::new("libLLVM-19.so"));
        if cfg!(any(test, feature = "demo")) {
            system()
        } else {
            Library::new("libjitter-orc-19.so").or_else(|_| system())
        }
    }
    .context("loading LLVM 19 for ORC")?;
    let api = Api::resolve(library)?;
    let (mut major, mut minor, mut patch) = (0, 0, 0);
    // SAFETY: The three version outputs point to live unsigned integers.
    unsafe { (api.LLVMGetVersion)(&mut major, &mut minor, &mut patch) };
    ensure!(
        major == 19,
        "expected LLVM 19, found {major}.{minor}.{patch}"
    );
    // SAFETY: OnceLock serializes target registration before use.
    unsafe {
        (api.LLVMInitializeX86TargetInfo)();
        (api.LLVMInitializeX86Target)();
        (api.LLVMInitializeX86TargetMC)();
        (api.LLVMInitializeX86AsmPrinter)();
        (api.LLVMInitializeX86AsmParser)();
    }
    Ok(api)
}

#[test]
fn demo_and_orc_share_target_registration() {
    initialize().unwrap();
    assert!(std::ptr::fn_addr_eq(
        api().LLVMInitializeX86Target,
        LLVMInitializeX86Target as unsafe extern "C" fn(),
    ));
}

macro_rules! bindings {
    ($($name:ident($($arg:ty),*) -> $ret:ty;)+) => {
        // Check every signature against llvm-sys without linking its symbols.
        $(const _: unsafe extern "C" fn($($arg),*) -> $ret = $name;)+
        #[allow(non_snake_case)]
        pub(super) struct Api {
            _library: Library,
            $(pub(super) $name: unsafe extern "C" fn($($arg),*) -> $ret,)+
        }
        impl Api {
            fn resolve(library: Library) -> Result<Self> {
                // SAFETY: Each symbol name is the same identifier as its
                // checked C binding. Keeping the handle pins the pointers.
                unsafe { Ok(Self {
                    $($name: *library.get(concat!(stringify!($name), "\0").as_bytes())
                        .context(concat!("resolving LLVM 19 symbol ", stringify!($name)))?,)+
                    _library: library,
                }) }
            }
        }
    }
}

bindings! {
    LLVMCreateMemoryBufferWithMemoryRangeCopy(*const libc::c_char, libc::size_t, *const libc::c_char) -> LLVMMemoryBufferRef;
    LLVMCreateStringError(*const libc::c_char) -> LLVMErrorRef;
    LLVMDisposeErrorMessage(*mut libc::c_char) -> ();
    LLVMGetErrorMessage(LLVMErrorRef) -> *mut libc::c_char;
    LLVMGetVersion(*mut libc::c_uint, *mut libc::c_uint, *mut libc::c_uint) -> ();
    LLVMInitializeX86AsmParser() -> ();
    LLVMInitializeX86AsmPrinter() -> ();
    LLVMInitializeX86Target() -> ();
    LLVMInitializeX86TargetInfo() -> ();
    LLVMInitializeX86TargetMC() -> ();
    LLVMOrcAbsoluteSymbols(LLVMOrcCSymbolMapPairs, usize) -> LLVMOrcMaterializationUnitRef;
    LLVMOrcCreateCustomCAPIDefinitionGenerator(LLVMOrcCAPIDefinitionGeneratorTryToGenerateFunction, *mut libc::c_void, LLVMOrcDisposeCAPIDefinitionGeneratorFunction) -> LLVMOrcDefinitionGeneratorRef;
    LLVMOrcCreateCustomMaterializationUnit(*const libc::c_char, *mut libc::c_void, LLVMOrcCSymbolFlagsMapPairs, libc::size_t, LLVMOrcSymbolStringPoolEntryRef, LLVMOrcMaterializationUnitMaterializeFunction, LLVMOrcMaterializationUnitDiscardFunction, LLVMOrcMaterializationUnitDestroyFunction) -> LLVMOrcMaterializationUnitRef;
    LLVMOrcCreateLLJIT(*mut LLVMOrcLLJITRef, LLVMOrcLLJITBuilderRef) -> LLVMErrorRef;
    LLVMOrcCreateLocalIndirectStubsManager(*const libc::c_char) -> LLVMOrcIndirectStubsManagerRef;
    LLVMOrcCreateLocalLazyCallThroughManager(*const libc::c_char, LLVMOrcExecutionSessionRef, LLVMOrcJITTargetAddress, *mut LLVMOrcLazyCallThroughManagerRef) -> LLVMErrorRef;
    LLVMOrcDisposeIndirectStubsManager(LLVMOrcIndirectStubsManagerRef) -> ();
    LLVMOrcDisposeLLJIT(LLVMOrcLLJITRef) -> LLVMErrorRef;
    LLVMOrcDisposeLazyCallThroughManager(LLVMOrcLazyCallThroughManagerRef) -> ();
    LLVMOrcDisposeMaterializationResponsibility(LLVMOrcMaterializationResponsibilityRef) -> ();
    LLVMOrcDisposeMaterializationUnit(LLVMOrcMaterializationUnitRef) -> ();
    LLVMOrcExecutionSessionLookup(LLVMOrcExecutionSessionRef, LLVMOrcLookupKind, LLVMOrcCJITDylibSearchOrder, usize, LLVMOrcCLookupSet, usize, LLVMOrcExecutionSessionLookupHandleResultFunction, *mut libc::c_void) -> ();
    LLVMOrcExecutionSessionSetErrorReporter(LLVMOrcExecutionSessionRef, LLVMOrcErrorReporterFunction, *mut libc::c_void) -> ();
    LLVMOrcJITDylibAddGenerator(LLVMOrcJITDylibRef, LLVMOrcDefinitionGeneratorRef) -> ();
    LLVMOrcJITDylibClear(LLVMOrcJITDylibRef) -> LLVMErrorRef;
    LLVMOrcJITDylibDefine(LLVMOrcJITDylibRef, LLVMOrcMaterializationUnitRef) -> LLVMErrorRef;
    LLVMOrcLLJITAddObjectFile(LLVMOrcLLJITRef, LLVMOrcJITDylibRef, LLVMMemoryBufferRef) -> LLVMErrorRef;
    LLVMOrcLLJITGetExecutionSession(LLVMOrcLLJITRef) -> LLVMOrcExecutionSessionRef;
    LLVMOrcLLJITGetMainJITDylib(LLVMOrcLLJITRef) -> LLVMOrcJITDylibRef;
    LLVMOrcLLJITGetObjLinkingLayer(LLVMOrcLLJITRef) -> LLVMOrcObjectLayerRef;
    LLVMOrcLLJITGetTripleString(LLVMOrcLLJITRef) -> *const libc::c_char;
    LLVMOrcLLJITLookup(LLVMOrcLLJITRef, *mut LLVMOrcExecutorAddress, *const libc::c_char) -> LLVMErrorRef;
    LLVMOrcLLJITMangleAndIntern(LLVMOrcLLJITRef, *const libc::c_char) -> LLVMOrcSymbolStringPoolEntryRef;
    LLVMOrcLazyReexports(LLVMOrcLazyCallThroughManagerRef, LLVMOrcIndirectStubsManagerRef, LLVMOrcJITDylibRef, LLVMOrcCSymbolAliasMapPairs, libc::size_t) -> LLVMOrcMaterializationUnitRef;
    LLVMOrcMaterializationResponsibilityFailMaterialization(LLVMOrcMaterializationResponsibilityRef) -> ();
    LLVMOrcMaterializationResponsibilityGetExecutionSession(LLVMOrcMaterializationResponsibilityRef) -> LLVMOrcExecutionSessionRef;
    LLVMOrcMaterializationResponsibilityGetTargetDylib(LLVMOrcMaterializationResponsibilityRef) -> LLVMOrcJITDylibRef;
    LLVMOrcObjectLayerEmit(LLVMOrcObjectLayerRef, LLVMOrcMaterializationResponsibilityRef, LLVMMemoryBufferRef) -> ();
    LLVMOrcSymbolStringPoolEntryStr(LLVMOrcSymbolStringPoolEntryRef) -> *const libc::c_char;
}
