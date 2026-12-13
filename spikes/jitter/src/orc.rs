//! ORC and guest frames are confined to one application thread.
use crate::{Bytes, Client, Function, Origin, Program, Timings, timing::Trace};
use anyhow::{Context, Result, bail, ensure};
use llvm_sys::{
    core::*,
    error::*,
    orc2::{lljit::*, *},
    target::*,
};
use std::{
    ffi::{CStr, CString, c_void},
    panic::{AssertUnwindSafe, catch_unwind},
    ptr::null_mut,
    sync::{Arc, Mutex, Once},
};

#[link(name = "LLVM-19")]
unsafe extern "C" {}

pub(crate) fn initialize() {
    static INIT: Once = Once::new();
    INIT.call_once(|| unsafe {
        LLVMInitializeX86TargetInfo();
        LLVMInitializeX86Target();
        LLVMInitializeX86TargetMC();
        LLVMInitializeX86AsmPrinter();
        LLVMInitializeX86AsmParser();
    });
}

#[derive(Default, Debug)]
pub struct Execution {
    pub results: Vec<u64>,
    pub materialized: Vec<String>,
}
#[derive(Default)]
struct Report {
    error: Option<String>,
    names: Vec<String>,
}
type Shared = Arc<Mutex<Report>>;
pub(crate) trait Resolver: Send + Sync {
    fn timings(&self) -> Option<&Timings>;
    fn observe_links(&self) -> bool {
        false
    }
    fn linked(&self) {}
    fn fetch(&self, f: &Function, trace: Trace) -> Result<Bytes>;
}
impl Resolver for Client {
    fn timings(&self) -> Option<&Timings> {
        self.timings.as_ref()
    }
    fn fetch(&self, f: &Function, trace: Trace) -> Result<Bytes> {
        self.blocking_request(f.clone(), trace)
    }
}
struct Request {
    client: Arc<dyn Resolver>,
    f: Function,
    log: Shared,
    jit: LLVMOrcLLJITRef,
}

fn check(error: LLVMErrorRef) -> Result<()> {
    if error.is_null() {
        return Ok(());
    }
    unsafe {
        let msg = LLVMGetErrorMessage(error);
        let s = CStr::from_ptr(msg).to_string_lossy().into_owned();
        LLVMDisposeErrorMessage(msg);
        bail!("ORC: {s}")
    }
}
extern "C" fn report(ctx: *mut c_void, e: LLVMErrorRef) {
    let log = unsafe { &*ctx.cast::<Mutex<Report>>() };
    if let Err(e) = check(e) {
        log.lock()
            .unwrap_or_else(|p| p.into_inner())
            .error
            .get_or_insert_with(|| e.to_string());
    }
}
// Each MU owns exactly one Box. ORC calls materialize OR destroy, never both.
extern "C" fn destroy(ctx: *mut c_void) {
    drop(unsafe { Box::from_raw(ctx.cast::<Request>()) });
}
extern "C" fn discard(_: *mut c_void, _: LLVMOrcJITDylibRef, _: LLVMOrcSymbolStringPoolEntryRef) {}
// The lookup takes ownership of the interned name and calls ready exactly
// once, including on link failure. The callback owns this box.
struct Observer {
    trace: Trace,
    listener: Option<Arc<dyn Resolver>>,
}
extern "C" fn ready(error: LLVMErrorRef, _: LLVMOrcCSymbolMapPairs, _: usize, ctx: *mut c_void) {
    let observer = unsafe { Box::from_raw(ctx.cast::<Observer>()) };
    let err = check(error).err();
    let success = err.is_none();
    if let Some(probe) = observer.trace {
        probe.finish(err.map(|e| e.to_string()));
    }
    if success && let Some(client) = observer.listener {
        client.linked();
    }
}

impl Request {
    fn observe_ready(&self, mr: LLVMOrcMaterializationResponsibilityRef, trace: Trace) {
        let listener = self.client.observe_links().then(|| self.client.clone());
        if trace.is_none() && listener.is_none() {
            return;
        }
        let observer = Box::new(Observer { trace, listener });
        // Attach an asynchronous Ready lookup to the body already being
        // materialized. Waiting here would deadlock the emitting thread.
        let name = CString::new(self.f.body()).expect("validated name");
        unsafe {
            let mut order = LLVMOrcCJITDylibSearchOrderElement {
                JD: LLVMOrcMaterializationResponsibilityGetTargetDylib(mr),
                JDLookupFlags:
                    LLVMOrcJITDylibLookupFlags::LLVMOrcJITDylibLookupFlagsMatchAllSymbols,
            };
            let mut symbol = LLVMOrcCLookupSetElement {
                Name: LLVMOrcLLJITMangleAndIntern(self.jit, name.as_ptr()),
                LookupFlags: LLVMOrcSymbolLookupFlags::LLVMOrcSymbolLookupFlagsRequiredSymbol,
            };
            LLVMOrcExecutionSessionLookup(
                LLVMOrcMaterializationResponsibilityGetExecutionSession(mr),
                LLVMOrcLookupKind::LLVMOrcLookupKindStatic,
                &mut order,
                1,
                &mut symbol,
                1,
                ready,
                Box::into_raw(observer).cast(),
            );
        }
    }
}

extern "C" fn materialize(ctx: *mut c_void, mr: LLVMOrcMaterializationResponsibilityRef) {
    let request = unsafe { Box::from_raw(ctx.cast::<Request>()) };
    let trace = request
        .client
        .timings()
        .map(|t| t.start(&request.f, Origin::Lazy));
    let fetched = catch_unwind(AssertUnwindSafe(|| {
        request.client.fetch(&request.f, trace.clone())
    }));
    let data = match fetched {
        Ok(Ok(data)) => data,
        other => {
            let msg = match other {
                Ok(Err(e)) => e.to_string(),
                _ => "resolver panicked".into(),
            };
            if let Some(probe) = trace {
                probe.finish(Some(msg.clone()));
            }
            request
                .log
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .error
                .get_or_insert_with(|| format!("{}: {msg}", request.f.name()));
            unsafe {
                LLVMOrcMaterializationResponsibilityFailMaterialization(mr);
                LLVMOrcDisposeMaterializationResponsibility(mr);
            }
            return;
        }
    };
    if let Some(probe) = &trace {
        probe.object();
    }
    request.observe_ready(mr, trace);
    request
        .log
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .names
        .push(request.f.name().to_owned());
    unsafe {
        let buf = LLVMCreateMemoryBufferWithMemoryRangeCopy(
            data.as_ptr().cast(),
            data.len(),
            c"function.o".as_ptr(),
        );
        // Transfers ownership of the responsibility and copied buffer to ORC.
        LLVMOrcObjectLayerEmit(LLVMOrcLLJITGetObjLinkingLayer(request.jit), mr, buf);
    }
}

// Only for the pure fixture ABI. Poisoned executions return no result.
thread_local! {static FAILED:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};}
extern "C" fn failed(_: u64) -> u64 {
    FAILED.set(true);
    0
}
fn flags() -> LLVMJITSymbolFlags {
    use LLVMJITSymbolGenericFlags::*;
    LLVMJITSymbolFlags {
        GenericFlags: LLVMJITSymbolGenericFlagsExported as u8
            | LLVMJITSymbolGenericFlagsCallable as u8,
        TargetFlags: 0,
    }
}

pub(crate) struct Session {
    jit: LLVMOrcLLJITRef,
    stubs: LLVMOrcIndirectStubsManagerRef,
    lazy: LLVMOrcLazyCallThroughManagerRef,
    log: Shared,
}
impl Drop for Session {
    fn drop(&mut self) {
        unsafe {
            // First discard unmaterialized units that borrow the managers.
            // Both managers can retain interned names owned by LLJIT's
            // ExecutionSession, so dispose them before destroying LLJIT.
            let jd = LLVMOrcLLJITGetMainJITDylib(self.jit);
            if let Err(err) = check(LLVMOrcJITDylibClear(jd)) {
                eprintln!("{err}");
            }
            if !self.lazy.is_null() {
                LLVMOrcDisposeLazyCallThroughManager(self.lazy);
            }
            if !self.stubs.is_null() {
                LLVMOrcDisposeIndirectStubsManager(self.stubs);
            }
            if let Err(err) = check(LLVMOrcDisposeLLJIT(self.jit)) {
                eprintln!("{err}");
            }
        }
    }
}
impl Session {
    pub(crate) fn new(
        program: &Program,
        client: Arc<dyn Resolver>,
        failure: extern "C" fn(u64) -> u64,
    ) -> Result<Self> {
        initialize();
        unsafe {
            let mut jit = null_mut();
            check(LLVMOrcCreateLLJIT(&mut jit, null_mut()))?;
            let mut s = Self {
                jit,
                stubs: null_mut(),
                lazy: null_mut(),
                log: Shared::default(),
            };
            let triple = LLVMOrcLLJITGetTripleString(jit);
            let es = LLVMOrcLLJITGetExecutionSession(jit);
            LLVMOrcExecutionSessionSetErrorReporter(
                es,
                report,
                Arc::as_ptr(&s.log).cast_mut().cast(),
            );
            s.stubs = LLVMOrcCreateLocalIndirectStubsManager(triple);
            ensure!(!s.stubs.is_null(), "no ORC stubs for target");
            check(LLVMOrcCreateLocalLazyCallThroughManager(
                triple,
                es,
                failure as *const () as u64,
                &mut s.lazy,
            ))?;
            for f in program.functions() {
                s.register(&client, f)?;
            }
            Ok(s)
        }
    }
    fn intern(&self, name: &str) -> LLVMOrcSymbolStringPoolEntryRef {
        let name = CString::new(name).expect("validated name");
        unsafe { LLVMOrcLLJITMangleAndIntern(self.jit, name.as_ptr()) }
    }
    fn define(&self, mu: LLVMOrcMaterializationUnitRef) -> Result<()> {
        unsafe {
            let err = LLVMOrcJITDylibDefine(LLVMOrcLLJITGetMainJITDylib(self.jit), mu);
            if !err.is_null() {
                LLVMOrcDisposeMaterializationUnit(mu);
            }
            check(err)
        }
    }
    fn register(&self, client: &Arc<dyn Resolver>, f: &Function) -> Result<()> {
        unsafe {
            let req = Box::new(Request {
                client: client.clone(),
                f: f.clone(),
                log: self.log.clone(),
                jit: self.jit,
            });
            let mut symbol = LLVMOrcCSymbolFlagsMapPair {
                Name: self.intern(&f.body()),
                Flags: flags(),
            };
            let mu = LLVMOrcCreateCustomMaterializationUnit(
                c"jitter".as_ptr(),
                Box::into_raw(req).cast(),
                &mut symbol,
                1,
                null_mut(),
                materialize,
                discard,
                destroy,
            );
            self.define(mu)?;
            let mut pair = LLVMOrcCSymbolAliasMapPair {
                Name: self.intern(&f.gate()),
                Entry: LLVMOrcCSymbolAliasMapEntry {
                    Name: self.intern(&f.body()),
                    Flags: flags(),
                },
            };
            self.define(LLVMOrcLazyReexports(
                self.lazy,
                self.stubs,
                LLVMOrcLLJITGetMainJITDylib(self.jit),
                &mut pair,
                1,
            ))
        }
    }
    fn lookup(&self, symbol: &str) -> Result<u64> {
        let name = CString::new(symbol)?;
        let mut addr = 0;
        let lookup = unsafe { check(LLVMOrcLLJITLookup(self.jit, &mut addr, name.as_ptr())) };
        self.check_error()?;
        lookup?;
        Ok(addr)
    }
    pub(crate) fn check_error(&self) -> Result<()> {
        if let Some(error) = self
            .log
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .error
            .take()
        {
            bail!("{error}")
        }
        Ok(())
    }
    pub(crate) fn prelink(&self, f: &Function) -> Result<()> {
        self.lookup(&f.body())?;
        self.lookup(&f.gate())?;
        Ok(())
    }
    pub(crate) fn take_names(&self) -> Vec<String> {
        std::mem::take(&mut self.log.lock().unwrap().names)
    }
    pub(crate) fn run(&self, entry: &Function, inputs: Vec<u64>) -> Result<Execution> {
        let addr = self.lookup(&entry.gate())?;
        ensure!(addr != 0, "null entry");
        // The API requires a trusted backend/store and the exact unary C ABI.
        let entry = unsafe { std::mem::transmute::<u64, extern "C" fn(u64) -> u64>(addr) };
        let mut results = vec![];
        for arg in inputs {
            let n = entry(arg);
            self.check_error()?;
            ensure!(!FAILED.get(), "lazy call-through failed");
            results.push(n);
        }
        Ok(Execution {
            results,
            materialized: self.take_names(),
        })
    }
}
impl Client {
    /// Execute one immutable snapshot on its own thread. All inputs share stubs.
    ///
    /// # Safety
    /// The store, compiler, backend and program must be trusted. Every object
    /// must implement the pure unary u64 C ABI, including all call edges.
    /// No guest threads, exceptions, escaped pointers or side effects on error.
    pub async unsafe fn execute(&self, program: Program, inputs: Vec<u64>) -> Result<Execution> {
        let client = self.clone();
        let (tx, rx) = tokio::sync::oneshot::channel();
        std::thread::Builder::new()
            .name("jitter-app".into())
            .spawn(move || {
                let result = Session::new(&program, Arc::new(client), failed)
                    .and_then(|s| s.run(&program.get("main")?, inputs));
                let _ = tx.send(result);
            })?;
        rx.await.context("application thread stopped")?
    }
}
