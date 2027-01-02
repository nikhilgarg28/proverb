//! Native object generation for the current core fragment, for the machine that
//! this runs on.
mod abi;
mod helpers;
mod layout;
mod lower;

use abi::Abi;
use cranelift_codegen::{
    Context,
    incremental_cache::CacheKvStore,
    ir,
    settings::{self, Configurable},
};
use cranelift_module::{
    DataDescription, DataId, FuncId, Linkage as NativeLinkage, Module, ModuleReloc,
};
use cranelift_object::{ObjectBuilder, ObjectModule};
use layout::Layout;
use proverb_codegen::{Binding, Options, Prepared, Reference, Result, c_call::Convention, wait};
use proverb_erase::{Linkage, Program, Stmt, Type, TypeId, map_items};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, btree_map::Entry};
use std::sync::Arc;
use std::time::Instant;
use target_lexicon::{BinaryFormat, Triple};

const UNSUPPORTED: &str = "the Cranelift backend supports Linux on x86-64 and 64-bit ARM, and macOS on Apple silicon; use the C backend on this host";

#[derive(Clone, Debug, Default)]
pub struct NativeOptions {
    pub optimize: bool,
    /// Retain textual Cranelift IR for diagnostics/profiling; off by default.
    pub retain_ir: bool,
}
pub struct Output {
    pub object: Vec<u8>,
    pub ir: Option<String>,
    pub target: String,
    /// Nonoverlapping wall-clock stages; the per-function work is parallel.
    pub lower_compile_ms: f64,
    /// Worker time, which can overlap across functions.
    pub lower_work_ms: f64,
    pub compile_work_ms: f64,
    pub object_ms: f64,
    pub reused_functions: usize,
    pub compiled_functions: usize,
}

/// A local store shared by parallel native-code jobs. Cranelift validates
/// the compiled stencil against the current function and reapplies relocations.
pub trait FunctionCache: Sync {
    fn read(&self, slot: usize, key: &[u8]) -> Option<Vec<u8>>;
    fn write(&self, slot: usize, key: &[u8], bytes: &[u8]);
}

struct Stencils<'a>(&'a dyn FunctionCache, usize);

impl CacheKvStore for Stencils<'_> {
    fn get(&self, key: &[u8]) -> Option<Cow<'_, [u8]>> {
        self.0.read(self.1, key).map(Cow::Owned)
    }

    fn insert(&mut self, key: &[u8], val: Vec<u8>) {
        self.0.write(self.1, key, &val);
    }
}
#[derive(Clone)]
struct Decl {
    id: FuncId,
    abi: Abi,
    local: bool,
}
#[derive(Clone, Copy)]
enum Kind {
    Core(usize),
    Trusted(usize),
    Export(usize),
    Entry(usize),
    Report(usize),
    Helper(Helper),
}
impl Kind {
    /// Where its machine code is kept, if it is.
    fn cache_slot(self) -> Option<usize> {
        match self {
            Self::Core(id) | Self::Trusted(id) => Some(id * 3),
            Self::Export(id) => Some(id * 3 + 1),
            Self::Entry(id) | Self::Report(id) => Some(id * 3 + 2),
            Self::Helper(_) => None,
        }
    }
}
struct Job {
    decl: Decl,
    kind: Kind,
}
struct Shared<'a> {
    p: &'a Program,
    type_ids: &'a HashMap<&'a Type, TypeId>,
    layouts: &'a [Layout],
    functions: &'a Declared<Decl>,
    /// The functions whose address is given to foreign code, as it calls them.
    foreign: &'a BTreeMap<usize, Decl>,
    /// The C function that each function without a body calls, if any.
    imports: &'a HashMap<usize, Decl>,
    /// Of the C library, where a body here takes or returns system memory.
    aligned_alloc: Option<Decl>,
    free: Option<Decl>,
    convention: Convention,
    /// Of the C library, for waits: what `wait::call` names.
    waits: BTreeMap<&'static str, Decl>,
    /// Writes a message to `stderr`. A unit reports it to its host instead.
    fputs: Option<Decl>,
    /// Tells the test launcher which assertion fails, before the abort.
    assertion: Option<Decl>,
    abort: Decl,
    wide_div_rem: Option<[Decl; 4]>,
    messages: &'a [(DataId, usize)],
    stderr: Option<DataId>,
    statics: &'a Declared<(DataId, bool)>,
    /// Where the program uses the slot stack or threads.
    helpers: Option<Helpers>,
    bindings: &'a BTreeMap<String, Binding>,
    target: cranelift_codegen::isa::TargetFrontendConfig,
}

/// The functions for programs with several threads.
struct Helpers {
    declared: Vec<(Helper, Decl)>,
    /// What their bodies use, in the object that defines them.
    system: Option<System>,
}
struct System {
    /// The `[base, top]` of each thread.
    state: DataId,
    malloc: Decl,
    free: Decl,
    create: Decl,
    join: Decl,
}
impl Helpers {
    fn get(&self, helper: Helper) -> &Decl {
        let found = self.declared.iter().find(|(h, _)| *h == helper);
        &found.expect("a declared helper").1
    }
}

/// What one object declares, by its number in the program and in that order.
/// An object of a large program declares a small part of it.
struct Declared<T>(Vec<(usize, T)>);

impl<T> Declared<T> {
    fn get(&self, id: usize) -> Option<&T> {
        // where everything is declared, each stands at its own number
        let at = match self.0.get(id) {
            Some((at, _)) if *at == id => id,
            _ => self.0.binary_search_by_key(&id, |(at, _)| *at).ok()?,
        };
        Some(&self.0[at].1)
    }
}

/// What every object of a program reads of its whole.
struct Whole<'a> {
    layouts: Vec<Layout>,
    type_ids: HashMap<&'a Type, TypeId>,
    /// Whether it divides integers of 128 bits.
    wide: bool,
    slot_stack: bool,
    threads: bool,
}

impl<'a> Whole<'a> {
    fn new(p: &'a Program) -> Result<Self> {
        let types = p.types.iter().enumerate();
        Ok(Self {
            layouts: layout::layouts(p)?,
            type_ids: types.map(|(i, t)| (t, TypeId(i))).collect(),
            wide: (p.types.iter()).any(|t| matches!(t, Type::Integer { bits: 128, .. })),
            slot_stack: p.uses_slot_stack(),
            threads: p.uses_threads(),
        })
    }
}

/// Only a function's body can take the address that foreign code calls.
pub const NO_FOREIGN_FN: &str = "a static refers to a function by the address foreign code calls";

/// Image-wide storage layout shared by independently emitted units
/// and the AOT slot stack, in base and top order.
pub const SLOT_STORAGE: [(&str, u64, u64); 2] = [
    (
        "pv_slot_base",
        proverb_erase::SLOT_STACK_BYTES,
        proverb_erase::SLOT_ALIGN,
    ),
    ("pv_slot_top", 8, 8),
];
/// What compiled code calls to run on several threads, of which an object of a
/// native program defines its own copies and a unit's host has them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Helper {
    /// The calling thread's `[base, top]`, where `base` is a region of the
    /// given size, made when the thread first asks.
    Scratch,
    /// Starts a thread that calls a function once with a pointer. Gives the
    /// thread's handle, or zero.
    Start,
    /// What the system calls in a new thread.
    Enter,
    /// Waits for a thread. Gives the pointer that its function gave.
    Join,
}
impl Helper {
    const ALL: [Self; 4] = [Self::Scratch, Self::Start, Self::Enter, Self::Join];
    fn name(self) -> &'static str {
        match self {
            Self::Scratch => "scratch",
            Self::Start => "thread_start",
            Self::Enter => "thread_enter",
            Self::Join => "thread_join",
        }
    }
    fn params(self) -> usize {
        match self {
            Self::Start => 2,
            Self::Scratch | Self::Enter | Self::Join => 1,
        }
    }
}

const MESSAGES: &[&str] = &[
    "proverb: integer addition overflow\n",
    "proverb: integer subtraction overflow\n",
    "proverb: integer multiplication overflow\n",
    "proverb: assertion failed\n",
    "proverb: explicit abort\n",
    "proverb: allocation failed\n",
    "proverb: invalid enum tag\n",
    "proverb: core function reached its end\n",
    "proverb: integer division overflow\n",
    "proverb: integer division by zero\n",
    "proverb: integer negation overflow\n",
    "proverb: integer conversion overflow\n",
    "proverb: integer shift overflow\n",
    "proverb: negative shift count\n",
    "proverb: slot stack overflow\n",
    "proverb: a slice from foreign code has more bytes than any object can\n",
];

/// The same diagnostics as the AOT abort path. The isolated process
/// reports a message index, which never addresses memory in another image.
pub fn abort_message(payload: u64) -> Option<&'static str> {
    MESSAGES.get(usize::try_from(payload).ok()?).copied()
}

pub fn emit(p: &Program, options: &Options, native: &NativeOptions) -> Result<Output> {
    emit_prepared(&Prepared::new(p, options)?, native)
}
pub fn emit_prepared(prepared: &Prepared<'_>, native: &NativeOptions) -> Result<Output> {
    emit_impl(prepared, native, None, None)
}
pub fn emit_executable_prepared(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: proverb_codegen::Entry<'_>,
) -> Result<Output> {
    entry.check_program(prepared.program())?;
    emit_impl(prepared, native, Some(entry.function()), None)
}

pub fn emit_cached(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: Option<proverb_codegen::Entry<'_>>,
    cache: &dyn FunctionCache,
) -> Result<Output> {
    if let Some(entry) = entry {
        entry.check_program(prepared.program())?;
    }
    emit_impl(prepared, native, entry.map(|e| e.function()), Some(cache))
}

/// Functions defined in one object. Cross-object calls use hidden symbols.
/// A single object owns the runtime statics shared by all partitions.
pub struct ObjectPart<'a> {
    pub functions: &'a BTreeSet<usize>,
    pub defines_statics: bool,
}

/// Emits a program as several objects, each on any thread.
pub struct ObjectParts<'a> {
    prepared: &'a Prepared<'a>,
    whole: Whole<'a>,
    isa: Arc<dyn cranelift_codegen::isa::TargetIsa>,
    retain_ir: bool,
    entry: Option<usize>,
}

impl<'a> ObjectParts<'a> {
    pub fn new(
        prepared: &'a Prepared<'a>,
        native: &NativeOptions,
        entry: Option<proverb_codegen::Entry<'_>>,
    ) -> Result<Self> {
        if let Some(entry) = entry {
            entry.check_program(prepared.program())?;
        }
        Ok(Self {
            prepared,
            whole: Whole::new(prepared.program())?,
            isa: native_isa(native)?,
            retain_ir: native.retain_ir,
            entry: entry.map(|e| e.function()),
        })
    }

    /// Its functions are compiled on up to `threads` threads.
    pub fn emit(
        &self,
        part: ObjectPart<'_>,
        cache: Option<&dyn FunctionCache>,
        threads: usize,
    ) -> Result<Output> {
        emit_input(
            Input::Aot(self.prepared),
            &self.whole,
            self.isa.clone(),
            self.retain_ir,
            self.entry,
            cache,
            Some(part),
            threads,
        )
    }
}
/// Code bytes are reusable only when the effective ISA and settings agree.
pub fn object_context(native: &NativeOptions) -> Result<String> {
    Ok(UnitBackend::new(native)?.identity)
}

/// Freeze the effective settings once for a revision. Each parallel object
/// job owns its own module and codegen scratch, sharing only the ISA.
pub struct UnitBackend {
    isa: Arc<dyn cranelift_codegen::isa::TargetIsa>,
    identity: String,
    retain_ir: bool,
}

impl UnitBackend {
    pub fn new(native: &NativeOptions) -> Result<Self> {
        // Jitter links ELF objects on every system.
        let isa = isa(native, BinaryFormat::Elf)?;
        use std::fmt::Write;
        let mut identity = format!("{}\n{}\n", isa.triple(), isa.flags());
        for flag in isa.isa_flags() {
            writeln!(identity, "{flag}").unwrap();
        }
        Ok(Self {
            isa,
            identity,
            retain_ir: native.retain_ir,
        })
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }
}

/// Emit a pointer table and its length for a separate native launcher.
/// Function signatures are checked in the program that defines the entries.
pub fn emit_address_table(
    native: &NativeOptions,
    table: &str,
    count: &str,
    entries: &[&str],
) -> Result<Vec<u8>> {
    let isa = native_isa(native)?;
    let width = isa.pointer_bytes() as usize;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(
            isa,
            "proverb-table",
            cranelift_module::default_libcall_names(),
        )
        .map_err(|e| e.to_string())?,
    );
    let mut data = DataDescription::new();
    let size = width
        .checked_mul(entries.len())
        .filter(|&size| u32::try_from(size).is_ok())
        .ok_or("native address table is too large")?;
    data.define(vec![0; size].into_boxed_slice());
    data.set_align(width as u64);
    for (index, name) in entries.iter().enumerate() {
        let entry = module
            .declare_function(name, NativeLinkage::Import, &module.make_signature())
            .map_err(|e| e.to_string())?;
        let entry = module.declare_func_in_data(entry, &mut data);
        data.write_function_addr((index * width) as u32, entry);
    }
    let table = module
        .declare_data(table, NativeLinkage::Hidden, false, false)
        .map_err(|e| e.to_string())?;
    module
        .define_data(table, &data)
        .map_err(|e| e.to_string())?;
    let count = module
        .declare_data(count, NativeLinkage::Hidden, false, false)
        .map_err(|e| e.to_string())?;
    data.clear();
    data.define(
        (entries.len() as u64).to_le_bytes()[..width]
            .to_vec()
            .into_boxed_slice(),
    );
    data.set_align(width as u64);
    module
        .define_data(count, &data)
        .map_err(|e| e.to_string())?;
    module.finish().emit().map_err(|e| e.to_string())
}

/// For objects that the linker of this system takes.
fn native_isa(native: &NativeOptions) -> Result<Arc<dyn cranelift_codegen::isa::TargetIsa>> {
    isa(native, BinaryFormat::host())
}

/// For this processor and the calls of this system.
fn isa(
    native: &NativeOptions,
    format: BinaryFormat,
) -> Result<Arc<dyn cranelift_codegen::isa::TargetIsa>> {
    let mut flags = settings::builder();
    // It looks for mistakes of this crate, not of the program, and takes a
    // third of Cranelift's time. The tests are built with debug assertions,
    // so they run it.
    let verifier = cfg!(debug_assertions).to_string();
    let tls_model = match format {
        BinaryFormat::Macho => "macho",
        _ => "elf_gd",
    };
    for (name, value) in [
        ("opt_level", if native.optimize { "speed" } else { "none" }),
        ("is_pic", "true"),
        ("enable_verifier", &verifier),
        ("enable_llvm_abi_extensions", "true"),
        ("preserve_frame_pointers", "true"),
        ("unwind_info", "false"),
        // A frame of a page or more touches each page of it in order, so that
        // a stack overflow always faults on the guard page.
        ("enable_probestack", "true"),
        // The storage of a thread, which `System::state` is.
        ("tls_model", tls_model),
        ("probestack_strategy", "inline"),
    ] {
        flags.set(name, value).map_err(|e| e.to_string())?;
    }
    let triple = Triple {
        binary_format: format,
        ..Triple::host()
    };
    let mut builder = cranelift_codegen::isa::lookup(triple).map_err(|e| e.to_string())?;
    cranelift_native::infer_native_flags(&mut builder).map_err(str::to_string)?;
    builder
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())
}

fn emit_impl(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: Option<usize>,
    cache: Option<&dyn FunctionCache>,
) -> Result<Output> {
    emit_input(
        Input::Aot(prepared),
        &Whole::new(prepared.program())?,
        native_isa(native)?,
        native.retain_ir,
        entry,
        cache,
        None,
        prepared.options().threads,
    )
}

impl UnitBackend {
    /// A pure, self-contained instance with one exported body. All other
    /// declarations refer to lazy call gates. The report adapter alone has
    /// Jitter's host entry ABI. Internal calls retain Proverb's ordinary ABI.
    pub fn emit_unit(&self, unit: &proverb_codegen::Unit, report: bool) -> Result<Output> {
        let p = unit.program();
        let symbols = unit.symbols();
        let f = &p.functions[0];
        if report {
            let valid = matches!(p.types[f.result.0],Type::Struct(i) if
            p.structs[i].fields.iter().map(|field| (field.name.as_str(),&p.types[field.ty.0])).eq([("failed",&Type::U32),("code",&Type::U32)]));
            if !f.params.is_empty() || !valid {
                return Err("invalid report entry".into());
            }
        }
        emit_input(
            Input::Unit(unit, &symbols, report),
            &Whole::new(p)?,
            self.isa.clone(),
            self.retain_ir,
            None,
            None,
            None,
            1,
        )
    }
}
/// Check every initializer before launch and collect its relocations.
/// Plain imports can wait until first link to allocate their payload.
pub fn check_image_data(
    data: &proverb_codegen::ImageData,
    relocate: impl FnMut(u32, Reference) -> Result<()>,
) -> Result<()> {
    write_static(
        data.program(),
        data.item(),
        |ty| data.layout(ty),
        relocate,
        |_, _| {},
    )
}

/// The image linker writes gate addresses into the validated relocation
/// slots. All other bytes follow exactly the AOT writer.
pub fn image_bytes(data: &proverb_codegen::ImageData) -> Result<Vec<u8>> {
    static_bytes(
        data.program(),
        data.item(),
        |ty| data.layout(ty),
        |_, _| Ok(()),
    )
}

fn static_bytes<'a>(
    p: &Program,
    s: &proverb_erase::Static,
    lookup: impl Fn(TypeId) -> Option<&'a Layout>,
    relocate: impl FnMut(u32, Reference) -> Result<()>,
) -> Result<Vec<u8>> {
    let size = lookup(s.ty).ok_or("missing native static layout")?.size;
    let mut bytes = vec![0; size as usize];
    write_static(p, s, lookup, relocate, |at, word| {
        bytes[at..at + word.len()].copy_from_slice(word);
    })?;
    Ok(bytes)
}

fn write_static<'a>(
    p: &Program,
    s: &proverb_erase::Static,
    lookup: impl Fn(TypeId) -> Option<&'a Layout>,
    mut relocate: impl FnMut(u32, Reference) -> Result<()>,
    mut write: impl FnMut(usize, &[u8]),
) -> Result<()> {
    let layout_of = |ty| lookup(ty).ok_or("missing native static layout");
    let layout = layout_of(s.ty)?;
    layout::static_parts(p, s, &lookup, |offset, part| {
        let at = offset as usize;
        let (size, value) = match part {
            layout::StaticPart::Tag { value: v, bytes: n } => {
                write(at, &v.to_le_bytes()[..n]);
                return Ok(());
            }
            layout::StaticPart::Address(id) => {
                if layout_of(p.statics[id].ty)?.size == 0 {
                    write(
                        at,
                        &proverb_codegen::native_layout::no_bytes_address(p).to_le_bytes(),
                    );
                    return Ok(());
                }
                return relocate(offset, Reference::Static(id));
            }
            layout::StaticPart::Length(value) => (8, value),
            layout::StaticPart::Scalar(ty, value) => (layout_of(ty)?.size as usize, value),
        };
        if at
            .checked_add(size)
            .is_none_or(|end| end > layout.size as usize)
        {
            return Err("native static word exceeds its layout".into());
        }
        if let proverb_erase::Operand::Function(callee) = value {
            return relocate(offset, Reference::Function(*callee));
        }
        let bits = match value {
            proverb_erase::Operand::U32(n) => u128::from(*n),
            proverb_erase::Operand::Integer { value, .. } => value.bits(),
            proverb_erase::Operand::Bool(b) => u128::from(*b),
            proverb_erase::Operand::Char(n) => u128::from(*n),
            proverb_erase::Operand::Unit => 0,
            // A witness in a member table.
            proverb_erase::Operand::SizeOf(t) => u128::from(layout_of(*t)?.size),
            proverb_erase::Operand::OffsetOf(t, i) => u128::from(layout_of(*t)?.fields[*i]),
            proverb_erase::Operand::AlignOf(t) => u128::from(layout_of(*t)?.align),
            proverb_erase::Operand::SpareOf(t, part) => layout_of(*t)?.spare(*part).into(),
            proverb_erase::Operand::EnumOf(t, i) => {
                let order = p.target.unwrap_or_default().endian;
                layout_of(*t)?.enum_word(*i, order).into()
            }
            _ => return Err("unsupported native static initializer".into()),
        };
        let word = bits.to_le_bytes();
        write(at, word.get(..size).ok_or("invalid static word width")?);
        Ok(())
    })
}

enum Input<'a> {
    Aot(&'a Prepared<'a>),
    Unit(&'a proverb_codegen::Unit, &'a [String], bool),
}

#[allow(clippy::too_many_arguments)]
fn emit_input(
    input: Input<'_>,
    whole: &Whole<'_>,
    isa: Arc<dyn cranelift_codegen::isa::TargetIsa>,
    retain_ir: bool,
    entry: Option<usize>,
    cache: Option<&dyn FunctionCache>,
    part: Option<ObjectPart<'_>>,
    threads: usize,
) -> Result<Output> {
    let convention = Convention::host().ok_or(UNSUPPORTED)?;
    let started = Instant::now();
    let mut local_options = Options::default();
    let (p, options, prepared, lazy) = match input {
        Input::Aot(a) => (a.program(), a.options(), Some(a), None),
        Input::Unit(u, names, report) => {
            if let Some(binding) = u.binding() {
                let name = u.program().functions[0].name.clone();
                local_options.bindings.insert(name, binding.clone());
            }
            (u.program(), &local_options, None, Some((names, report)))
        }
    };
    if p.target
        .is_some_and(|t| t != proverb_target::Target::host())
    {
        return Err("core target assumptions do not match the native backend; use C emission with a matching target toolchain".into());
    }
    let layouts = &whole.layouts;
    let target = isa.triple().to_string();
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "proverb", cranelift_module::default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let declare =
        |m: &mut ObjectModule, name: &str, abi: Abi, linkage: NativeLinkage| -> Result<Decl> {
            let id = m
                .declare_function(name, linkage, &abi.sig)
                .map_err(|e| e.to_string())?;
            Ok(Decl {
                id,
                abi,
                local: linkage == NativeLinkage::Local,
            })
        };
    let defines = |id| {
        prepared.map_or(id == 0, |a| a.emits(id))
            && part.as_ref().is_none_or(|p| p.functions.contains(&id))
    };
    let defines_statics = part.as_ref().is_none_or(|p| p.defines_statics);
    // The functions and statics it declares, in order. One of several
    // objects declares what it defines and what that refers to.
    let every = |count| (0..count).collect::<Vec<_>>();
    let (function_ids, static_ids) = match &part {
        None => (every(p.functions.len()), every(p.statics.len())),
        Some(part) => {
            let mut functions = part.functions.clone();
            let mut statics = BTreeSet::new();
            for &id in part.functions {
                proverb_codegen::references(&p.functions[id], |item| match item {
                    proverb_codegen::Reference::Function(id)
                    | proverb_codegen::Reference::ForeignFn(id) => {
                        functions.insert(id);
                    }
                    proverb_codegen::Reference::Static(id) => {
                        statics.insert(id);
                    }
                });
            }
            if part.defines_statics {
                statics.extend(0..p.statics.len());
                // A member table refers to the functions it holds.
                let emitted = (p.statics.iter().enumerate())
                    .filter(|(id, _)| prepared.is_some_and(|a| a.emits_static(*id)));
                for (_, s) in emitted {
                    functions.extend(s.init.iter().filter_map(|o| match o {
                        proverb_erase::Operand::Function(id) => Some(*id),
                        _ => None,
                    }));
                }
            }
            (
                functions.into_iter().collect(),
                statics.into_iter().collect(),
            )
        }
    };
    let mut reports_assertions = false;
    // The functions whose address the code here gives to foreign code.
    let mut given = BTreeSet::new();
    let mut foreign = BTreeMap::new();
    for &id in &function_ids {
        if defines(id) {
            proverb_codegen::references(&p.functions[id], |referenced_item| {
                if let proverb_codegen::Reference::ForeignFn(callee) = referenced_item {
                    given.insert(callee);
                }
            });
        }
    }
    let mut functions = Declared(Vec::with_capacity(function_ids.len()));
    let mut jobs = Vec::new();
    for &id in &function_ids {
        let f = &p.functions[id];
        let defined = defines(id);
        if defined && proverb_erase::chapter13::assertions::parameter(f).is_some() {
            reports_assertions = true;
        }
        if !defined && lazy.is_none() && part.is_none() {
            continue;
        }
        let linkage = match (defined, part.is_some()) {
            (false, _) => NativeLinkage::Import,
            (true, true) => NativeLinkage::Hidden,
            (true, false) => NativeLinkage::Local,
        };
        let (name, linkage) = match lazy {
            Some((names, _)) if !defined => {
                (format!("jitter_call_{}", names[id]), NativeLinkage::Import)
            }
            Some((names, false)) => (format!("jitter_body_{}", names[id]), NativeLinkage::Export),
            _ => (format!("pv_f{id}"), linkage),
        };
        let decl = declare(&mut module, &name, Abi::internal(p, f), linkage)?;
        if defined {
            jobs.push(Job {
                decl: decl.clone(),
                kind: if f.body.is_some() {
                    Kind::Core(id)
                } else {
                    Kind::Trusted(id)
                },
            });
        }
        functions.0.push((id, decl));
    }
    for &id in &function_ids {
        let f = &p.functions[id];
        if lazy.is_none() && defines(id) && f.body.is_some() && !f.linkage.is_internal() {
            let (name, linkage) = match &f.linkage {
                Linkage::Export(name) => (name.clone(), NativeLinkage::Export),
                _ if part.is_some() => (format!("pv_c{id}"), NativeLinkage::Hidden),
                _ => (format!("pv_c{id}"), NativeLinkage::Local),
            };
            let decl = declare(&mut module, &name, Abi::c(p, f, layouts)?, linkage)?;
            foreign.insert(id, decl.clone());
            jobs.push(Job {
                decl,
                kind: Kind::Export(id),
            });
        }
    }
    // An import, or a function that another part of the program defines.
    if let Some(prepared) = prepared {
        for id in given {
            if let Entry::Vacant(e) = foreign.entry(id) {
                let abi = Abi::c(p, &p.functions[id], layouts)?;
                let name = prepared.foreign_symbol(id);
                e.insert(declare(&mut module, &name, abi, NativeLinkage::Import)?);
            }
        }
    }
    if let Some(id) = entry.filter(|&id| defines(id)) {
        let mut sig = module.make_signature();
        sig.returns.push(ir::AbiParam::new(ir::types::I32));
        let abi = Abi {
            sig,
            args: vec![],
            result: abi::Pass::Scalar(ir::types::I32),
            sret: false,
        };
        let decl = declare(&mut module, "main", abi, NativeLinkage::Export)?;
        jobs.push(Job {
            decl,
            kind: Kind::Entry(id),
        });
    }
    if let Some((names, true)) = lazy {
        let mut sig = module.make_signature();
        sig.params.push(ir::AbiParam::new(ir::types::I64));
        sig.returns.push(ir::AbiParam::new(ir::types::I64));
        let abi = Abi {
            sig,
            args: vec![],
            result: abi::Pass::Scalar(ir::types::I64),
            sret: false,
        };
        let decl = declare(
            &mut module,
            &format!("jitter_body_{}", names[0]),
            abi,
            NativeLinkage::Export,
        )?;
        jobs.push(Job {
            decl,
            kind: Kind::Report(0),
        });
    }
    let imported = |module: &mut ObjectModule,
                    name: &str,
                    args: &[ir::Type],
                    result: Option<ir::Type>|
     -> Result<Decl> {
        let mut sig = module.make_signature();
        sig.params
            .extend(args.iter().copied().map(ir::AbiParam::new));
        sig.returns.extend(result.map(ir::AbiParam::new));
        let abi = Abi {
            sig,
            args: args.iter().copied().map(abi::Pass::Scalar).collect(),
            result: result.map_or(abi::Pass::Void, abi::Pass::Scalar),
            sret: false,
        };
        declare(module, name, abi, NativeLinkage::Import)
    };
    use ir::types::{I32, I64, I128};
    let abort = if prepared.is_some() {
        imported(&mut module, "abort", &[], None)?
    } else {
        imported(&mut module, "jitter_abort", &[I64], None)?
    };
    let wide_div_rem = if whole.wide {
        Some([
            imported(&mut module, "__udivti3", &[I128, I128], Some(I128))?,
            imported(&mut module, "__divti3", &[I128, I128], Some(I128))?,
            imported(&mut module, "__umodti3", &[I128, I128], Some(I128))?,
            imported(&mut module, "__modti3", &[I128, I128], Some(I128))?,
        ])
    } else {
        None
    };
    let fputs = match prepared {
        Some(_) => Some(imported(&mut module, "fputs", &[I64, I64], Some(I32))?),
        None => None,
    };
    let assertion = match prepared {
        Some(_) if reports_assertions => {
            Some(imported(&mut module, "pv_test_assertion", &[I64], None)?)
        }
        _ => None,
    };
    let bodies = || (function_ids.iter()).filter(|&&id| defines(id));
    let statements = || bodies().flat_map(|&id| &p.functions[id].statements);
    let allocates = |s: &Stmt| matches!(s, Stmt::Assign(_, proverb_erase::Value::TryAlloc(..)));
    let aligned_alloc = match statements().any(allocates) {
        true => Some(imported(
            &mut module,
            "aligned_alloc",
            &[I64, I64],
            Some(I64),
        )?),
        false => None,
    };
    let free = match statements().any(|s| matches!(s, Stmt::Free(_))) {
        true => Some(imported(&mut module, "free", &[I64], None)?),
        false => None,
    };
    let mut waits = BTreeMap::new();
    for s in statements() {
        let step = match s {
            Stmt::Wait(..) => wait::Step::Wait,
            Stmt::Wake { all, .. } => wait::Step::Wake { all: *all },
            _ => continue,
        };
        let call = wait::call(convention, step);
        if let Entry::Vacant(new) = waits.entry(call.function) {
            let args = vec![I64; call.args.len()];
            new.insert(imported(&mut module, call.function, &args, None)?);
        }
    }
    let mut imports = HashMap::new();
    for &id in &function_ids {
        let f = &p.functions[id];
        if !defines(id) || f.body.is_some() {
            continue;
        }
        // the compiler writes some bodies itself, such as that of a call
        // through a C pointer
        let Some(binding) = options.bindings.get(&f.name) else {
            continue;
        };
        let decl = match binding {
            Binding::AllocU32 => imported(&mut module, "malloc", &[I64], Some(I64))?,
            Binding::AlignedAlloc => {
                imported(&mut module, "aligned_alloc", &[I64, I64], Some(I64))?
            }
            Binding::Free => imported(&mut module, "free", &[I64], None)?,
            Binding::InitU32 | Binding::ReadU32 | Binding::TakeU32 => continue,
            Binding::External(name) => {
                let name = match lazy {
                    Some(_) => format!("jitter_outside_{name}"),
                    None => name.clone(),
                };
                let abi = Abi::c(p, f, layouts)?;
                declare(&mut module, &name, abi, NativeLinkage::Import)?
            }
        };
        imports.insert(id, decl);
    }
    let (stderr, messages) = if prepared.is_some() {
        // The variable that C's `stderr` is.
        let stderr = match convention {
            Convention::X86_64 | Convention::Arm64 => "stderr",
            Convention::AppleArm64 => "__stderrp",
        };
        let stderr = module
            .declare_data(stderr, NativeLinkage::Import, false, false)
            .map_err(|e| e.to_string())?;
        let mut messages = Vec::new();
        for message in MESSAGES {
            let id = module
                .declare_anonymous_data(false, false)
                .map_err(|e| e.to_string())?;
            let mut data = DataDescription::new();
            data.define(
                message
                    .bytes()
                    .chain([0])
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
            );
            module.define_data(id, &data).map_err(|e| e.to_string())?;
            messages.push((id, message.len()));
        }
        (Some(stderr), messages)
    } else {
        (None, Vec::new())
    };
    let mut statics = Declared(Vec::with_capacity(static_ids.len()));
    for index in static_ids {
        let s = &p.statics[index];
        let layout = &layouts[s.ty.0];
        // A localized unit already contains only its own immutable data.
        if prepared.is_some_and(|a| !a.emits_static(index)) || layout.size == 0 {
            continue;
        }
        if lazy.is_some() {
            let name = proverb_codegen::image_symbol(p, index);
            let id = module
                .declare_data(
                    &format!("jitter_data_{name}"),
                    NativeLinkage::Import,
                    false,
                    false,
                )
                .map_err(|e| e.to_string())?;
            // Image storage may be outside the PC-relative addressing range.
            statics.0.push((index, (id, false)));
            continue;
        }
        let writable = p.writes_static(s);
        let id = if part.is_some() {
            let linkage = if defines_statics {
                NativeLinkage::Hidden
            } else {
                NativeLinkage::Import
            };
            module.declare_data(&format!("pv_static{index}"), linkage, writable, false)
        } else {
            module.declare_anonymous_data(writable, false)
        }
        .map_err(|e| e.to_string())?;
        statics.0.push((index, (id, defines_statics)));
    }
    // A static can hold the address of any other one.
    for (index, (id, defined)) in &statics.0 {
        if !defined {
            continue;
        }
        let s = &p.statics[*index];
        let layout = &layouts[s.ty.0];
        let mut data = DataDescription::new();
        let bytes = static_bytes(
            p,
            s,
            |ty| layouts.get(ty.0),
            |at, address| {
                match address {
                    Reference::Function(callee) => {
                        let decl = functions
                            .get(callee)
                            .ok_or("a static refers to a function that is not compiled")?;
                        let func = module.declare_func_in_data(decl.id, &mut data);
                        data.write_function_addr(at, func);
                    }
                    Reference::Static(other) => {
                        let (id, _) = statics
                            .get(other)
                            .ok_or("a static refers to one without storage")?;
                        let other = module.declare_data_in_data(*id, &mut data);
                        data.write_data_addr(at, other, 0);
                    }
                    Reference::ForeignFn(_) => return Err(NO_FOREIGN_FN.into()),
                }
                Ok(())
            },
        )?;
        data.define(bytes.into_boxed_slice());
        data.set_align(u64::from(layout.align));
        module.define_data(*id, &data).map_err(|e| e.to_string())?;
    }
    let mut helpers = None;
    if whole.slot_stack || whole.threads {
        let word = ir::types::I64;
        let mut declared = vec![];
        for helper in Helper::ALL {
            let mut sig = module.make_signature();
            sig.params = vec![ir::AbiParam::new(word); helper.params()];
            sig.returns.push(ir::AbiParam::new(word));
            let abi = Abi {
                sig,
                args: vec![abi::Pass::Scalar(word); helper.params()],
                result: abi::Pass::Scalar(word),
                sret: false,
            };
            let host = if prepared.is_none() { "jitter" } else { "pv" };
            if prepared.is_none() && helper == Helper::Enter {
                continue;
            }
            let linkage = match (prepared.is_some() && defines_statics, part.is_some()) {
                (false, _) => NativeLinkage::Import,
                (true, true) => NativeLinkage::Hidden,
                (true, false) => NativeLinkage::Local,
            };
            let name = format!("{host}_{}", helper.name());
            let decl = declare(&mut module, &name, abi, linkage)?;
            if prepared.is_some() && defines_statics {
                jobs.push(Job {
                    decl: decl.clone(),
                    kind: Kind::Helper(helper),
                });
            }
            declared.push((helper, decl));
        }
        let system = if prepared.is_some() && defines_statics {
            let id = (module.declare_data("pv_scratch_state", NativeLinkage::Local, true, true))
                .map_err(|e| e.to_string())?;
            let mut data = DataDescription::new();
            data.define_zeroinit(16);
            data.set_align(8);
            module.define_data(id, &data).map_err(|e| e.to_string())?;
            Some(System {
                state: id,
                malloc: imported(&mut module, "malloc", &[I64], Some(I64))?,
                free: imported(&mut module, "free", &[I64], None)?,
                create: imported(&mut module, "pthread_create", &[I64; 4], Some(I32))?,
                join: imported(&mut module, "pthread_join", &[I64; 2], Some(I32))?,
            })
        } else {
            None
        };
        helpers = Some(Helpers { declared, system });
    }
    let shared = Shared {
        helpers,
        p,
        type_ids: &whole.type_ids,
        layouts,
        functions: &functions,
        foreign: &foreign,
        imports: &imports,
        aligned_alloc,
        free,
        convention,
        waits,
        fputs,
        assertion,
        abort,
        wide_div_rem,
        messages: &messages,
        stderr,
        statics: &statics,
        bindings: &options.bindings,
        target: module.target_config(),
    };
    let results = map_items(jobs.len(), threads, |index| -> Result<_> {
        let started = Instant::now();
        let job = &jobs[index];
        let mut context = Context::new();
        context.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, job.decl.id.as_u32()),
            job.decl.abi.sig.clone(),
        );
        lower::function(&mut context.func, &shared, job)?;
        let text = retain_ir.then(|| context.func.display().to_string());
        let lower_work_ms = started.elapsed().as_secs_f64() * 1000.0;
        let started = Instant::now();
        let slot = cache.zip(job.kind.cache_slot());
        let reused = if let Some((cache, slot)) = slot {
            context
                .compile_with_cache(
                    module.isa(),
                    &mut Stencils(cache, slot),
                    &mut Default::default(),
                )
                .map(|(_, reused)| reused)
        } else {
            context
                .compile(module.isa(), &mut Default::default())
                .map(|_| false)
        }
        .map_err(|e| format!("Cranelift compilation failed: {e:?}"))?;
        let code = context.compiled_code().unwrap();
        let relocations = code
            .buffer
            .relocs()
            .iter()
            .map(|r| ModuleReloc::from_mach_reloc(r, &context.func, job.decl.id))
            .collect::<Vec<_>>();
        Ok((
            code.buffer.min_alignment as u64,
            code.buffer.data().to_vec(),
            relocations,
            text,
            reused,
            lower_work_ms,
            started.elapsed().as_secs_f64() * 1000.0,
        ))
    });
    let lower_compile_ms = started.elapsed().as_secs_f64() * 1000.0;
    let started = Instant::now();
    let mut texts = String::new();
    let mut reused_functions = 0;
    let mut lower_work_ms = 0.0;
    let mut compile_work_ms = 0.0;
    for (job, result) in jobs.iter().zip(results) {
        let (alignment, bytes, relocs, text, reused, lowering, compiling) = result?;
        reused_functions += usize::from(reused);
        lower_work_ms += lowering;
        compile_work_ms += compiling;
        module
            .define_function_bytes(job.decl.id, alignment, &bytes, &relocs)
            .map_err(|e| e.to_string())?;
        if let Some(text) = text {
            texts.push_str(&text);
            texts.push('\n');
        }
    }
    let object = module.finish().emit().map_err(|e| e.to_string())?;
    Ok(Output {
        object,
        ir: retain_ir.then_some(texts),
        target,
        lower_compile_ms,
        lower_work_ms,
        compile_work_ms,
        object_ms: started.elapsed().as_secs_f64() * 1000.0,
        reused_functions,
        compiled_functions: jobs.len() - reused_functions,
    })
}
