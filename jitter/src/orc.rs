//! ORC and guest frames are confined to one application thread.
use crate::{Bytes, Client, Origin, Program, Timings, timing::Trace};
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
    fn data(&self, _name: &str) -> Result<Option<Allocation>> {
        Ok(None)
    }
    fn observe_links(&self) -> bool {
        false
    }
    fn linked(&self) {}
    fn declared(&self, names: &[&str]) -> Result<Vec<bool>>;
    fn fetch(&self, name: &str, trace: Trace) -> Result<Bytes>;
}
struct Local {
    client: Client,
    program: Program,
}
impl Resolver for Local {
    fn timings(&self) -> Option<&Timings> {
        self.client.timings.as_ref()
    }
    fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        Ok(names.iter().map(|n| self.program.contains(n)).collect())
    }
    fn fetch(&self, name: &str, trace: Trace) -> Result<Bytes> {
        self.client.blocking_request(self.program.get(name)?, trace)
    }
}
struct Request {
    client: Arc<dyn Resolver>,
    name: String,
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
        let name = CString::new(format!("jitter_body_{}", self.name)).expect("validated name");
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
        .map(|t| t.start(&request.name, Origin::Lazy));
    let fetched = catch_unwind(AssertUnwindSafe(|| {
        request.client.fetch(&request.name, trace.clone())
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
                .get_or_insert_with(|| format!("{}: {msg}", request.name));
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
        .push(request.name.clone());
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

pub(crate) type Region = (crate::Zeroed, Vec<(u32, String)>);

pub(crate) struct Session {
    jit: LLVMOrcLLJITRef,
    stubs: LLVMOrcIndirectStubsManagerRef,
    lazy: LLVMOrcLazyCallThroughManagerRef,
    log: Shared,
    // Allocations keep their addresses through moves of Session. They
    // are released only after Drop has disposed the JIT and its objects.
    data: Arc<Mutex<Vec<Vec<u8>>>>,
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
        client: Arc<dyn Resolver>,
        failure: extern "C" fn(u64) -> u64,
    ) -> Result<Self> {
        Self::with_runtime(client, failure, None)
    }
    pub(crate) fn with_runtime(
        client: Arc<dyn Resolver>,
        failure: extern "C" fn(u64) -> u64,
        abort: Option<extern "C" fn(u64) -> !>,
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
                data: Arc::default(),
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
            // The C generator owns a stable allocation. Session can move
            // (including into the child TLS slot) without invalidating it.
            let generator = Box::new(Generator {
                data: s.data.clone(),
                jit,
                stubs: s.stubs,
                lazy: s.lazy,
                log: s.log.clone(),
                client,
            });
            generator.define_runtime(abort)?;
            let dg = LLVMOrcCreateCustomCAPIDefinitionGenerator(
                generate,
                Box::into_raw(generator).cast(),
                dispose_generator,
            );
            LLVMOrcJITDylibAddGenerator(LLVMOrcLLJITGetMainJITDylib(jit), dg);
            Ok(s)
        }
    }
}

// Borrowed handles remain valid for every lookup. Disposal only drops the
// Rust fields and does not access the lazy managers during LLJIT teardown.
struct Generator {
    data: Arc<Mutex<Vec<Vec<u8>>>>,
    jit: LLVMOrcLLJITRef,
    stubs: LLVMOrcIndirectStubsManagerRef,
    lazy: LLVMOrcLazyCallThroughManagerRef,
    log: Shared,
    client: Arc<dyn Resolver>,
}
extern "C" fn dispose_generator(ctx: *mut c_void) {
    drop(unsafe { Box::from_raw(ctx.cast::<Generator>()) });
}

extern "C" fn generate(
    _: LLVMOrcDefinitionGeneratorRef,
    ctx: *mut c_void,
    _: *mut LLVMOrcLookupStateRef,
    _: LLVMOrcLookupKind,
    _: LLVMOrcJITDylibRef,
    _: LLVMOrcJITDylibLookupFlags,
    symbols: LLVMOrcCLookupSet,
    count: usize,
) -> LLVMErrorRef {
    let result = catch_unwind(AssertUnwindSafe(|| {
        let generator = unsafe { &*ctx.cast::<Generator>() };
        // LLVM owns the lookup set and its names for this callback only.
        // x86-64 Linux has no platform mangling prefix.
        let mut names = std::collections::BTreeSet::new();
        let mut data = std::collections::BTreeSet::new();
        for i in 0..count {
            let ptr = unsafe { (*symbols.add(i)).Name };
            let symbol = unsafe { CStr::from_ptr(LLVMOrcSymbolStringPoolEntryStr(ptr)) };
            let Ok(symbol) = symbol.to_str() else {
                continue;
            };
            if let Some(name) = symbol
                .strip_prefix("jitter_data_")
                .filter(|n| crate::valid_name(n))
            {
                data.insert(name);
            } else if let Some(name) = symbol
                .strip_prefix("jitter_call_")
                .or_else(|| symbol.strip_prefix("jitter_body_"))
                .filter(|n| crate::valid_name(n))
            {
                names.insert(name);
            }
        }
        // Plain bytes need no nested ORC lookup. Relocated tables are
        // already installed before any object can request them.
        for name in data {
            if let Some(mut allocation) = generator.client.data(name)? {
                let address = allocation.address();
                generator.data.lock().unwrap().push(allocation.bytes);
                publish_data(generator.jit, [(name, address)].into_iter())?;
            }
        }
        if names.is_empty() {
            return Ok(());
        }
        // Query only the pinned snapshot, once per miss batch. Leave absent
        // imports undefined so ORC diagnoses them even on untaken branches.
        let names: Vec<_> = names.into_iter().collect();
        let declared = generator.client.declared(&names)?;
        ensure!(
            declared.len() == names.len(),
            "invalid declaration response"
        );
        for (name, found) in names.into_iter().zip(declared) {
            if found {
                generator.register(name)?;
            }
        }
        Ok::<(), anyhow::Error>(())
    }));
    match result {
        Ok(Ok(())) => null_mut(),
        Ok(Err(e)) => {
            let msg = CString::new(e.to_string()).unwrap_or_default();
            unsafe { LLVMCreateStringError(msg.as_ptr()) }
        }
        Err(_) => unsafe { LLVMCreateStringError(c"symbol resolver panicked".as_ptr()) },
    }
}

// The Linux x86-64 compiler runtime supplies the same 128-bit division
// helpers used by native objects linked ahead of time.
unsafe extern "C" {
    fn __udivti3(a: u128, b: u128) -> u128;
    fn __divti3(a: i128, b: i128) -> i128;
    fn __umodti3(a: u128, b: u128) -> u128;
    fn __modti3(a: i128, b: i128) -> i128;
}

// These are compiler-generated SysV calls. Bind their addresses anew in
// each image so relocatable objects never depend on a process address.
// Both import checks use the same list as the linker.
const RUNTIME_HELPERS: [(&str, *const ()); 7] = [
    ("memcpy", libc::memcpy as *const ()),
    ("memmove", libc::memmove as *const ()),
    ("memset", libc::memset as *const ()),
    ("__udivti3", __udivti3 as *const ()),
    ("__divti3", __divti3 as *const ()),
    ("__umodti3", __umodti3 as *const ()),
    ("__modti3", __modti3 as *const ()),
];

const ABORT: &str = "jitter_abort";

pub(crate) fn is_runtime_helper(name: &str) -> bool {
    name == ABORT || RUNTIME_HELPERS.iter().any(|&(helper, _)| name == helper)
}

fn intern(jit: LLVMOrcLLJITRef, name: &str) -> LLVMOrcSymbolStringPoolEntryRef {
    let name = CString::new(name).expect("validated name");
    unsafe { LLVMOrcLLJITMangleAndIntern(jit, name.as_ptr()) }
}
fn define(jit: LLVMOrcLLJITRef, mu: LLVMOrcMaterializationUnitRef) -> Result<()> {
    unsafe {
        let err = LLVMOrcJITDylibDefine(LLVMOrcLLJITGetMainJITDylib(jit), mu);
        if !err.is_null() {
            LLVMOrcDisposeMaterializationUnit(mu);
        }
        check(err)
    }
}
impl Generator {
    // Only an isolated image provides the non-returning abort ABI.
    // Direct execution must never terminate the embedding process.
    fn define_runtime(&self, abort: Option<extern "C" fn(u64) -> !>) -> Result<()> {
        let mut pairs: Vec<_> = RUNTIME_HELPERS
            .into_iter()
            .chain(abort.map(|f| (ABORT, f as *const ())))
            .map(|(name, address)| LLVMOrcCSymbolMapPair {
                Name: intern(self.jit, name),
                Sym: LLVMJITEvaluatedSymbol {
                    Address: address as u64,
                    Flags: flags(),
                },
            })
            .collect();
        // LLVM takes ownership of the interned names and copies the array.
        define(self.jit, unsafe {
            LLVMOrcAbsoluteSymbols(pairs.as_mut_ptr(), pairs.len())
        })
    }

    fn register(&self, name: &str) -> Result<()> {
        unsafe {
            let req = Box::new(Request {
                client: self.client.clone(),
                name: name.to_owned(),
                log: self.log.clone(),
                jit: self.jit,
            });
            let mut symbol = LLVMOrcCSymbolFlagsMapPair {
                Name: intern(self.jit, &format!("jitter_body_{name}")),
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
            define(self.jit, mu)?;
            let mut pair = LLVMOrcCSymbolAliasMapPair {
                Name: intern(self.jit, &format!("jitter_call_{name}")),
                Entry: LLVMOrcCSymbolAliasMapEntry {
                    Name: intern(self.jit, &format!("jitter_body_{name}")),
                    Flags: flags(),
                },
            };
            define(
                self.jit,
                LLVMOrcLazyReexports(
                    self.lazy,
                    self.stubs,
                    LLVMOrcLLJITGetMainJITDylib(self.jit),
                    &mut pair,
                    1,
                ),
            )
        }
    }
}
pub(crate) struct Allocation {
    bytes: Vec<u8>,
    offset: usize,
    size: usize,
}
impl Allocation {
    pub(crate) fn new(size: usize, align: usize) -> Result<Self> {
        let len = crate::revision::allocation_size(size, align)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len)?;
        bytes.resize(len, 0u8);
        let offset = bytes.as_ptr().align_offset(align);
        ensure!(offset < align, "cannot align image data");
        Ok(Self {
            bytes,
            offset,
            size,
        })
    }
    pub(crate) fn contents(&mut self) -> &mut [u8] {
        &mut self.bytes[self.offset..self.offset + self.size]
    }
    fn address(&mut self) -> u64 {
        self.bytes.as_mut_ptr().wrapping_add(self.offset) as u64
    }
}

fn publish_data<'a>(
    jit: LLVMOrcLLJITRef,
    globals: impl Iterator<Item = (&'a str, u64)>,
) -> Result<()> {
    use LLVMJITSymbolGenericFlags::LLVMJITSymbolGenericFlagsExported;
    // Intern only after every allocation has succeeded. LLVM takes
    // ownership of these names when creating the materialization unit.
    let mut pairs: Vec<_> = globals
        .map(|(name, address)| LLVMOrcCSymbolMapPair {
            Name: intern(jit, &format!("jitter_data_{name}")),
            Sym: LLVMJITEvaluatedSymbol {
                Address: address,
                Flags: LLVMJITSymbolFlags {
                    GenericFlags: LLVMJITSymbolGenericFlagsExported as u8,
                    TargetFlags: 0,
                },
            },
        })
        .collect();
    define(jit, unsafe {
        LLVMOrcAbsoluteSymbols(pairs.as_mut_ptr(), pairs.len())
    })
}
impl Session {
    pub(crate) fn define_data(
        &mut self,
        zeroed: &[crate::Zeroed],
        initialized: &[Region],
        mut read: impl FnMut(&mut [u8]) -> std::io::Result<()>,
    ) -> Result<()> {
        let mut names = std::collections::HashSet::new();
        let mut addresses = Vec::with_capacity(zeroed.len() + initialized.len());
        let mut storage = Vec::with_capacity(addresses.capacity());
        let globals = zeroed
            .iter()
            .chain(initialized.iter().map(|(region, _)| region));
        for (i, d) in globals.clone().enumerate() {
            ensure!(
                crate::valid_name(&d.name) && names.insert(&d.name),
                "invalid or duplicate image data name"
            );
            let mut allocation = Allocation::new(d.bytes, d.align)?;
            addresses.push(allocation.address());
            if i >= zeroed.len() {
                read(allocation.contents())?;
            }
            storage.push(allocation.bytes);
        }
        if addresses.is_empty() {
            return Ok(());
        }
        // Resolve only after consuming the entire payload.
        // Never transmit addresses between processes or request a body.
        let mut gates = std::collections::HashMap::new();
        for (i, (region, functions)) in initialized.iter().enumerate() {
            let slot = zeroed.len() + i;
            let bytes = &mut storage[slot];
            let start = addresses[slot] as usize - bytes.as_ptr() as usize;
            let data = &mut bytes[start..start + region.bytes];
            let mut end = 0;
            for (offset, name) in functions {
                let at = *offset as usize;
                ensure!(
                    at >= end && at + 8 <= data.len(),
                    "invalid image relocation"
                );
                ensure!(crate::valid_name(name), "invalid image function name");
                end = at + 8;
                let gate = match gates.entry(name) {
                    std::collections::hash_map::Entry::Occupied(e) => *e.get(),
                    std::collections::hash_map::Entry::Vacant(e) => {
                        *e.insert(self.lookup(&format!("jitter_call_{name}"))?)
                    }
                };
                data[at..end].copy_from_slice(&gate.to_le_bytes());
            }
        }
        self.data.lock().unwrap().extend(storage);
        publish_data(self.jit, globals.map(|d| d.name.as_str()).zip(addresses))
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
    pub(crate) fn prelink(&self, name: &str) -> Result<()> {
        self.lookup(&format!("jitter_body_{name}"))?;
        self.lookup(&format!("jitter_call_{name}"))?;
        Ok(())
    }
    pub(crate) fn take_names(&self) -> Vec<String> {
        std::mem::take(&mut self.log.lock().unwrap().names)
    }
    pub(crate) fn run(&self, entry: &str, inputs: Vec<u64>) -> Result<Execution> {
        let addr = self.lookup(&format!("jitter_call_{entry}"))?;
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
                let result = program.get("main").and_then(|_| {
                    Session::new(Arc::new(Local { client, program }), failed)?.run("main", inputs)
                });
                let _ = tx.send(result);
            })?;
        rx.await.context("application thread stopped")?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Codegen, demo};

    struct RecordingResolver {
        program: Program,
        queries: Mutex<Vec<String>>,
    }
    impl Resolver for RecordingResolver {
        fn timings(&self) -> Option<&Timings> {
            None
        }
        fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
            self.queries
                .lock()
                .unwrap()
                .extend(names.iter().map(|n| n.to_string()));
            Ok(names.iter().map(|n| self.program.contains(n)).collect())
        }
        fn data(&self, name: &str) -> Result<Option<Allocation>> {
            self.queries.lock().unwrap().push(name.into());
            ensure!(name == "plain", "unexpected data lookup");
            let mut allocation = Allocation::new(3, 64)?;
            allocation.contents().copy_from_slice(&[4, 5, 6]);
            Ok(Some(allocation))
        }
        fn fetch(&self, name: &str, _: Trace) -> Result<Bytes> {
            let ir = match name {
                "main" => r#"[{"IfZero":["zero","inc"]}]"#,
                "inc" => r#"[{"Add":1}]"#,
                _ => bail!("unexpected materialization of {name}"),
            };
            Ok(demo::Llvm
                .emit(&self.program.get(name)?, ir.as_bytes())?
                .into())
        }
    }

    #[test]
    fn plain_data_is_requested_once_on_first_lookup() -> Result<()> {
        let resolver = Arc::new(RecordingResolver {
            program: demo::program(demo::EXAMPLE)?,
            queries: Mutex::default(),
        });
        let session = Session::new(resolver.clone(), failed)?;
        assert!(session.data.lock().unwrap().is_empty());
        assert!(resolver.queries.lock().unwrap().is_empty());
        let addr = session.lookup("jitter_data_plain")?;
        assert_eq!(addr % 64, 0);
        assert_eq!(session.lookup("jitter_data_plain")?, addr);
        assert_eq!(resolver.queries.lock().unwrap().as_slice(), ["plain"]);
        let allocations = session.data.lock().unwrap();
        assert_eq!(allocations.len(), 1);
        let at = addr as usize - allocations[0].as_ptr() as usize;
        assert_eq!(&allocations[0][at..at + 3], &[4, 5, 6]);
        Ok(())
    }

    #[test]
    fn image_storage_has_one_aligned_address_per_name_and_image() -> Result<()> {
        let resolver = Arc::new(RecordingResolver {
            program: demo::program(demo::EXAMPLE)?,
            queries: Mutex::default(),
        });
        let mut a = Session::new(resolver.clone(), failed)?;
        let mut b = Session::new(resolver.clone(), failed)?;
        let region = crate::Zeroed {
            name: "state".into(),
            bytes: 65,
            align: 64,
        };
        for globals in [
            vec![region.clone(), region.clone()],
            vec![crate::Zeroed {
                align: 3,
                ..region.clone()
            }],
            vec![crate::Zeroed {
                bytes: usize::MAX,
                ..region.clone()
            }],
            vec![crate::Zeroed {
                name: "invalid-name".into(),
                ..region.clone()
            }],
        ] {
            assert!(a.define_data(&globals, &[], |_| unreachable!()).is_err());
        }
        let values = crate::Zeroed {
            name: "values".into(),
            bytes: 3,
            align: 32,
        };
        let layout = [(values.clone(), vec![])];
        assert!(
            a.define_data(&[values], &layout, |_| unreachable!())
                .is_err()
        );
        assert!(
            a.define_data(&[], &layout, |buf| std::io::Read::read_exact(
                &mut &[1, 2][..],
                buf
            ))
            .is_err()
        );
        a.define_data(std::slice::from_ref(&region), &layout, |buf| {
            buf.copy_from_slice(&[1, 2, 3]);
            Ok(())
        })?;
        let data = a.lookup("jitter_data_values")?;
        assert_eq!(data % 32, 0);
        assert_eq!(data, a.lookup("jitter_data_values")?);
        let allocations = a.data.lock().unwrap();
        let bytes = allocations.last().unwrap();
        let at = data as usize - bytes.as_ptr() as usize;
        assert_eq!(&bytes[at..at + 3], &[1, 2, 3]);
        drop(allocations);
        b.define_data(&[region], &[], |_| unreachable!())?;
        let addr = a.lookup("jitter_data_state")?;
        assert_ne!(addr, 0);
        assert_eq!(addr % 64, 0);
        assert_eq!(a.lookup("jitter_data_state")?, addr);
        assert_ne!(b.lookup("jitter_data_state")?, addr);
        assert!(resolver.queries.lock().unwrap().is_empty());
        Ok(())
    }

    #[test]
    fn table_entries_reference_one_lazy_gate_without_loading_the_body() -> Result<()> {
        let resolver = Arc::new(RecordingResolver {
            program: demo::program(demo::EXAMPLE)?,
            queries: Mutex::default(),
        });
        let mut session = Session::new(resolver.clone(), failed)?;
        let table = crate::Zeroed {
            name: "table".into(),
            bytes: 24,
            align: 8,
        };
        let layout = |offsets: &[u32]| {
            [(
                table.clone(),
                offsets.iter().map(|&at| (at, "inc".to_owned())).collect(),
            )]
        };
        for invalid in [&[17][..], &[8, 12], &[8, 0]] {
            assert!(
                session
                    .define_data(&[], &layout(invalid), |_| Ok(()))
                    .is_err()
            );
        }
        session.define_data(&[], &layout(&[8, 16]), |buf| {
            buf.fill(42);
            Ok(())
        })?;
        let address = session.lookup("jitter_data_table")?;
        let gate = session.lookup("jitter_call_inc")?;
        let allocations = session.data.lock().unwrap();
        let storage = &allocations[0];
        let base = address as usize - storage.as_ptr() as usize;
        let bytes = &storage[base..base + 24];
        assert_eq!(&bytes[..8], &[42; 8]);
        assert_eq!(&bytes[8..16], &gate.to_le_bytes());
        assert_eq!(&bytes[16..], &gate.to_le_bytes());
        drop(allocations);
        assert!(session.take_names().is_empty());
        assert_eq!(resolver.queries.lock().unwrap().as_slice(), ["inc"]);
        let run = session.run("inc", vec![4])?;
        assert_eq!(run.results, [5]);
        assert_eq!(run.materialized, ["inc"]);
        Ok(())
    }

    #[test]
    fn runtime_helpers_are_image_bindings_and_never_request_a_body() -> Result<()> {
        let resolver = Arc::new(RecordingResolver {
            program: demo::program(demo::EXAMPLE)?,
            queries: Mutex::default(),
        });
        let session = Session::new(resolver.clone(), failed)?;
        for (name, address) in RUNTIME_HELPERS {
            assert!(is_runtime_helper(name));
            assert_eq!(session.lookup(name)?, address as u64);
        }
        assert!(session.lookup(ABORT).is_err());
        extern "C" fn stop(_: u64) -> ! {
            std::process::abort()
        }
        let isolated = Session::with_runtime(resolver.clone(), failed, Some(stop))?;
        assert_eq!(isolated.lookup(ABORT)?, stop as *const () as u64);
        assert!(is_runtime_helper(ABORT));
        assert!(!is_runtime_helper("jitter_abort_extra"));
        assert!(!is_runtime_helper("memcmp"));
        assert!(!is_runtime_helper("memcpy_extra"));
        assert!(session.take_names().is_empty());
        assert!(resolver.queries.lock().unwrap().is_empty());
        Ok(())
    }

    #[test]
    fn only_referenced_names_are_registered_and_only_calls_fetch_bodies() -> Result<()> {
        let resolver = Arc::new(RecordingResolver {
            program: demo::program(demo::EXAMPLE)?,
            queries: Mutex::default(),
        });
        let session = Session::new(resolver.clone(), failed)?;
        assert!(resolver.queries.lock().unwrap().is_empty());
        session.prelink("main")?;
        assert_eq!(session.take_names(), ["main"]);
        // An untaken branch needs a gate for relocation. Unreferenced
        // declarations in the same program must remain entirely invisible.
        let mut names = resolver.queries.lock().unwrap().clone();
        names.sort();
        assert_eq!(names, ["inc", "main", "zero"]);
        let run = session.run("main", vec![4, 8])?;
        assert_eq!(run.results, [5, 9]);
        assert_eq!(run.materialized, ["inc"]);
        assert_eq!(resolver.queries.lock().unwrap().len(), 3);
        Ok(())
    }
}
