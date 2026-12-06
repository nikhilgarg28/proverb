//! Native object generation for the current core fragment on Linux x86-64.
mod abi;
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
use proverb_codegen::{Binding, Options, Prepared, Result};
use proverb_erase::{Linkage, Program, Type, TypeId, map_items};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use std::time::Instant;

#[derive(Clone, Debug, Default)]
pub struct NativeOptions {
    pub skip_verifier: bool,
    pub optimize: bool,
    pub runtime: Runtime,
    /// Retain textual Cranelift IR for diagnostics/profiling; off by default.
    pub retain_ir: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Runtime {
    #[default]
    Hosted,
    LinuxExecutable,
    LinuxTest,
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
}
impl Kind {
    fn cache_slot(self, program: &Program) -> usize {
        let (id, role) = match self {
            Self::Core(id) | Self::Trusted(id) => (id, 0),
            Self::Export(id) => (id, 1),
            Self::Entry(id) => (id, 2),
        };
        // This is a bucket selector. Cranelift's full compilation key still
        // validates the entry, including after a collision.
        let mut hash = blake3::Hasher::new_derive_key("Proverb native stencil slot v1");
        hash.update(&[role]);
        hash.update(program.functions[id].name.as_bytes());
        usize::from_le_bytes(
            hash.finalize().as_bytes()[..size_of::<usize>()]
                .try_into()
                .unwrap(),
        )
    }
}
struct Job {
    decl: Decl,
    kind: Kind,
}
enum Abort {
    Hosted {
        fputs: Decl,
        abort: Decl,
        stderr: DataId,
    },
    Direct(Decl),
    DiagnosticIndex(Decl),
}

struct Imports {
    malloc: Decl,
    free: Decl,
    wide_div_rem: Option<[Decl; 4]>,
    external: BTreeMap<usize, Decl>,
}
struct Shared<'a> {
    p: &'a Program,
    type_ids: &'a HashMap<&'a Type, TypeId>,
    layouts: &'a [Layout],
    functions: &'a [Option<Decl>],
    addresses: &'a [Option<Decl>],
    imports: &'a Imports,
    messages: &'a [(DataId, usize)],
    abort: &'a Abort,
    statics: &'a [Option<DataId>],
    bindings: &'a BTreeMap<String, Binding>,
    target: cranelift_codegen::isa::TargetFrontendConfig,
}
const MESSAGES: &str = include_str!("abort_messages.txt");

pub fn emit(p: &Program, options: &Options, native: &NativeOptions) -> Result<Output> {
    emit_prepared(&Prepared::new(p, options)?, native)
}
pub fn emit_prepared(prepared: &Prepared<'_>, native: &NativeOptions) -> Result<Output> {
    emit_impl(&NativeProgram::new(prepared, native)?, None, None, None)
}
pub fn emit_executable_prepared(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: proverb_codegen::Entry<'_>,
) -> Result<Output> {
    entry.check_program(prepared.program())?;
    emit_impl(
        &NativeProgram::new(prepared, native)?,
        Some(entry.function()),
        None,
        None,
    )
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
    emit_impl(
        &NativeProgram::new(prepared, native)?,
        entry.map(|e| e.function()),
        Some(cache),
        None,
    )
}

/// Functions defined in one object. Cross-object calls use hidden symbols.
/// A single object owns the runtime statics shared by all partitions.
#[derive(Clone, Copy)]
pub struct ObjectPart<'a> {
    pub module_id: Option<[u8; 32]>,
    pub functions: &'a BTreeSet<usize>,
    pub defines_statics: bool,
}

impl ObjectPart<'_> {
    /// The imported function declarations both object emission and its cache
    /// key must observe, including functions whose addresses escape.
    pub fn referenced_functions(&self, program: &Program) -> BTreeSet<usize> {
        let mut referenced = BTreeSet::new();
        for &id in self.functions {
            proverb_codegen::references(&program.functions[id], |item| {
                if let proverb_codegen::Reference::Function(callee) = item {
                    referenced.insert(callee);
                }
            });
        }
        referenced
    }
}

pub fn emit_part(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: Option<proverb_codegen::Entry<'_>>,
    part: ObjectPart<'_>,
    cache: Option<&dyn FunctionCache>,
) -> Result<Output> {
    NativeProgram::new(prepared, native)?.emit_part(entry, part, cache)
}

/// Preparation shared by all object partitions for one verified program.
pub struct NativeProgram<'a, 'p> {
    prepared: &'a Prepared<'p>,
    native: &'a NativeOptions,
    isa: Arc<dyn cranelift_codegen::isa::TargetIsa>,
    layouts: Vec<Layout>,
    type_ids: HashMap<&'p Type, TypeId>,
}

impl<'a, 'p> NativeProgram<'a, 'p> {
    pub fn new(prepared: &'a Prepared<'p>, native: &'a NativeOptions) -> Result<Self> {
        if !cfg!(any(
            all(target_os = "linux", target_arch = "x86_64"),
            all(target_os = "macos", target_arch = "aarch64")
        )) {
            return Err("Cranelift supports Linux x86-64 and Apple Silicon macOS hosts; use the C backend on this host".into());
        }
        let p = prepared.program();
        if p.target
            .is_some_and(|t| t != proverb_target::Target::host())
        {
            return Err("core target assumptions do not match the native backend; use C emission with a matching target toolchain".into());
        }
        Ok(Self {
            prepared,
            native,
            layouts: layout::layouts(p)?,
            isa: native_isa(native)?,
            type_ids: p
                .types
                .iter()
                .enumerate()
                .map(|(i, t)| (t, TypeId(i)))
                .collect(),
        })
    }

    pub fn object_context(&self) -> String {
        isa_context(self.isa.as_ref(), self.native)
    }

    pub fn emit_part(
        &self,
        entry: Option<proverb_codegen::Entry<'_>>,
        part: ObjectPart<'_>,
        cache: Option<&dyn FunctionCache>,
    ) -> Result<Output> {
        if let Some(entry) = entry {
            entry.check_program(self.prepared.program())?;
        }
        emit_impl(self, entry.map(|e| e.function()), cache, Some(part))
    }
}

/// Code bytes are reusable only when the effective ISA and settings agree.
pub fn object_context(native: &NativeOptions) -> Result<String> {
    Ok(isa_context(native_isa(native)?.as_ref(), native))
}

fn isa_context(isa: &dyn cranelift_codegen::isa::TargetIsa, native: &NativeOptions) -> String {
    use std::fmt::Write;
    let mut identity = format!("{}\n{}\n", isa.triple(), isa.flags());
    for flag in isa.isa_flags() {
        writeln!(identity, "{flag}").unwrap();
    }
    writeln!(identity, "runtime={:?}", native.runtime).unwrap();
    identity
}

/// Emit a pointer table and its length for a separate native launcher.
/// Function signatures are checked in the program that defines the entries.
pub fn emit_address_table(
    native: &NativeOptions,
    table: &str,
    count: &str,
    entries: &[&str],
) -> Result<Vec<u8>> {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        use cranelift_object::object::{
            self,
            write::{Object, Relocation, StandardSection, Symbol, SymbolSection},
        };
        let mut object = Object::new(
            object::BinaryFormat::Elf,
            object::Architecture::X86_64,
            object::Endianness::Little,
        );
        let section = object.section_id(StandardSection::ReadOnlyData);
        let symbol = |name: &str, kind, scope, section, value, size| Symbol {
            name: name.as_bytes().to_vec(),
            value,
            size,
            kind,
            scope,
            weak: false,
            section,
            flags: object::SymbolFlags::None,
        };
        let count_pos =
            object.append_section_data(section, &(entries.len() as u64).to_le_bytes(), 8);
        object.add_symbol(symbol(
            count,
            object::SymbolKind::Data,
            object::SymbolScope::Linkage,
            SymbolSection::Section(section),
            count_pos,
            8,
        ));
        let size = entries
            .len()
            .checked_mul(4)
            .ok_or("test table is too large")?;
        let table_pos = object.append_section_data(section, &vec![0; size], 4);
        object.add_symbol(symbol(
            table,
            object::SymbolKind::Data,
            object::SymbolScope::Linkage,
            SymbolSection::Section(section),
            table_pos,
            size as u64,
        ));
        for (index, name) in entries.iter().enumerate() {
            let id = object.add_symbol(symbol(
                name,
                object::SymbolKind::Text,
                object::SymbolScope::Unknown,
                SymbolSection::Undefined,
                0,
                0,
            ));
            object
                .add_relocation(
                    section,
                    Relocation {
                        offset: table_pos + 4 * index as u64,
                        symbol: id,
                        addend: 0,
                        flags: object::RelocationFlags::Elf {
                            r_type: object::elf::R_X86_64_PC32,
                        },
                    },
                )
                .map_err(|e| e.to_string())?;
        }
        object.add_section(
            Vec::new(),
            b".note.GNU-stack".to_vec(),
            object::SectionKind::Other,
        );
        return object.write().map_err(|e| e.to_string());
    }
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
        .declare_data(
            table,
            NativeLinkage::Hidden,
            cfg!(target_os = "macos"),
            false,
        )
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
    let mut product = module.finish();
    if cfg!(target_os = "macos") {
        use cranelift_object::object::write::StandardSection;
        product.object.section_id(StandardSection::Text);
    }
    product.emit().map_err(|e| e.to_string())
}

fn native_isa(native: &NativeOptions) -> Result<Arc<dyn cranelift_codegen::isa::TargetIsa>> {
    let mut flags = settings::builder();
    let test_runtime = native.runtime == Runtime::LinuxTest;
    for (name, value) in [
        ("opt_level", if native.optimize { "speed" } else { "none" }),
        // Test modules use only nearby references. On x86-64 this emits
        // PC-relative LEA instead of routing private addresses through a GOT.
        ("is_pic", if test_runtime { "false" } else { "true" }),
        (
            "use_colocated_libcalls",
            if test_runtime { "true" } else { "false" },
        ),
        (
            "enable_verifier",
            if native.skip_verifier && !native.optimize {
                "false"
            } else {
                "true"
            },
        ),
        ("enable_llvm_abi_extensions", "true"),
        ("preserve_frame_pointers", "true"),
        ("unwind_info", "false"),
    ] {
        flags.set(name, value).map_err(|e| e.to_string())?;
    }
    cranelift_native::builder()
        .map_err(str::to_string)?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())
}

fn emit_impl(
    program: &NativeProgram<'_, '_>,
    entry: Option<usize>,
    cache: Option<&dyn FunctionCache>,
    part: Option<ObjectPart<'_>>,
) -> Result<Output> {
    let started = Instant::now();
    let prepared = program.prepared;
    let native = program.native;
    let p = prepared.program();
    let layouts = program.layouts.as_slice();
    let isa = program.isa.clone();
    let target = isa.triple().to_string();
    let stable_symbols = cfg!(all(target_os = "linux", target_arch = "x86_64"))
        && part.is_some()
        && !native.optimize;
    let colocated_partitions = cfg!(target_os = "macos") && part.is_some();
    let stable_names = stable_symbols || (colocated_partitions && !native.optimize);
    let libc = cranelift_module::default_libcall_names();
    let test_runtime = native.runtime == Runtime::LinuxTest;
    let libcalls = if test_runtime {
        Box::new(move |call| match call {
            ir::LibCall::Memcpy | ir::LibCall::Memmove => "pv_test_memmove".into(),
            ir::LibCall::Memset => "pv_test_memset".into(),
            _ => libc(call),
        })
    } else {
        libc
    };
    let mut builder = ObjectBuilder::new(isa, "proverb", libcalls).map_err(|e| e.to_string())?;
    builder.per_function_section(stable_symbols);
    let mut module = ObjectModule::new(builder);
    let c_convention = module.make_signature().call_conv;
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
    let mut functions = Vec::new();
    let mut addresses = Vec::new();
    let mut aliases = Vec::new();
    let mut jobs = Vec::new();
    let defines =
        |id| prepared.emits(id) && part.as_ref().is_none_or(|p| p.functions.contains(&id));
    let referenced = part
        .map(|part| part.referenced_functions(p))
        .unwrap_or_default();
    for (id, f) in p.functions.iter().enumerate() {
        let defined = defines(id);
        if !defined && !referenced.contains(&id) {
            addresses.push(None);
            functions.push(None);
            continue;
        }
        let linkage = match (defined, part.is_some()) {
            (false, _) => NativeLinkage::Import,
            (true, true) => NativeLinkage::Hidden,
            (true, false) => NativeLinkage::Local,
        };
        // The resolved core name includes the declaring item's namespace. Hex
        // escapes arbitrary spelling losslessly, inside the reserved C prefix.
        let name = if stable_names {
            use std::fmt::Write;
            let mut name = String::from("pv_dev_");
            for byte in f.name.bytes() {
                write!(name, "{byte:02x}").unwrap();
            }
            name
        } else {
            format!("pv_f{id}")
        };
        let abi = Abi::internal(p, f);
        let decl = if stable_symbols {
            // Both sides of these private references link into the same image.
            let mut canonical = declare(&mut module, &name, abi.clone(), NativeLinkage::Import)?;
            canonical.local = true;
            addresses.push(Some(canonical.clone()));
            if defined {
                let body = declare(
                    &mut module,
                    &format!("{name}.body"),
                    abi,
                    NativeLinkage::Local,
                )?;
                aliases.push((canonical.id, body.id));
                body
            } else {
                canonical
            }
        } else {
            let mut decl = declare(&mut module, &name, abi, linkage)?;
            // These partitions are linked together into one image and the
            // definitions have private linkage. A branch to another partition
            // can use a direct Mach-O relocation without a GOT lookup.
            decl.local |= colocated_partitions;
            addresses.push(Some(decl.clone()));
            decl
        };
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
        functions.push(Some(decl));
    }
    for (id, f) in p.functions.iter().enumerate() {
        if defines(id) && f.body.is_some() && !f.linkage.is_internal() {
            let (name, linkage) = match &f.linkage {
                Linkage::Export(name) => (name.clone(), NativeLinkage::Export),
                _ => (format!("pv_c{id}"), NativeLinkage::Local),
            };
            let decl = declare(
                &mut module,
                &name,
                Abi::c(p, f, layouts, c_convention)?,
                linkage,
            )?;
            jobs.push(Job {
                decl,
                kind: Kind::Export(id),
            });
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
    let mut imported = |name: &str, args: &[ir::Type], result: Option<ir::Type>| -> Result<Decl> {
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
        let mut decl = declare(&mut module, name, abi, NativeLinkage::Import)?;
        // The standalone image supplies a nearby definition. If linking
        // hosted, the platform linker supplies a nearby PLT entry.
        decl.local = test_runtime;
        Ok(decl)
    };
    use ir::types::{I32, I64, I128};
    let mut imports = Imports {
        malloc: imported("malloc", &[I64], Some(I64))?,
        free: imported("free", &[I64], None)?,
        wide_div_rem: if p
            .types
            .iter()
            .any(|t| matches!(t, Type::Integer { bits: 128, .. }))
        {
            Some([
                imported("__udivti3", &[I128, I128], Some(I128))?,
                imported("__divti3", &[I128, I128], Some(I128))?,
                imported("__umodti3", &[I128, I128], Some(I128))?,
                imported("__modti3", &[I128, I128], Some(I128))?,
            ])
        } else {
            None
        },
        external: BTreeMap::new(),
    };
    let abort = match native.runtime {
        Runtime::LinuxExecutable => {
            let digest = blake3::hash(MESSAGES.as_bytes());
            let mut diagnostic =
                imported(&format!("__proverb$dev_abort_v1_{digest}"), &[I32], None)?;
            // Both supported launchers define this hidden symbol in the
            // executable. Emit a direct PC-relative call in PIC builds.
            diagnostic.local = true;
            Abort::DiagnosticIndex(diagnostic)
        }
        Runtime::LinuxTest => Abort::Direct(imported("pv_test_abort", &[I64, I64], None)?),
        Runtime::Hosted => Abort::Hosted {
            fputs: imported("fputs", &[I64, I64], Some(I32))?,
            abort: imported("abort", &[], None)?,
            stderr: module
                .declare_data(
                    if cfg!(target_os = "macos") {
                        "__stderrp"
                    } else {
                        "stderr"
                    },
                    NativeLinkage::Import,
                    false,
                    false,
                )
                .map_err(|e| e.to_string())?,
        },
    };
    for &id in prepared.called() {
        let f = &p.functions[id];
        if defines(id)
            && f.body.is_none()
            && let Some(Binding::External(name)) = prepared.options().bindings.get(&f.name)
        {
            let mut decl = declare(
                &mut module,
                name,
                Abi::c(p, f, layouts, c_convention)?,
                NativeLinkage::Import,
            )?;
            decl.local = test_runtime;
            imports.external.insert(id, decl);
        }
    }
    let mut messages = Vec::new();
    if !matches!(abort, Abort::DiagnosticIndex(_)) {
        for message in MESSAGES.split_inclusive('\n') {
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
    }
    let mut statics = Vec::new();
    let defines_statics = part.as_ref().is_none_or(|p| p.defines_statics);
    for (index, s) in p.statics.iter().enumerate() {
        let layout = &layouts[s.ty.0];
        if !prepared.emits_static(index) || layout.size == 0 {
            statics.push(None);
            continue;
        }
        let id = if part.is_some() {
            let linkage = if defines_statics {
                NativeLinkage::Hidden
            } else {
                NativeLinkage::Import
            };
            module.declare_data(&format!("pv_static{index}"), linkage, false, false)
        } else {
            module.declare_anonymous_data(false, false)
        }
        .map_err(|e| e.to_string())?;
        statics.push(Some(id));
        if !defines_statics {
            continue;
        }
        let mut bytes = vec![0u8; layout.size as usize];
        let element = match p.types[s.ty.0] {
            Type::Array(t, _) => t,
            _ => s.ty,
        };
        let stride = layouts[element.0].size as usize;
        for (i, value) in s.init.iter().enumerate() {
            let bits = match value {
                proverb_erase::Operand::U32(n) => u128::from(*n),
                proverb_erase::Operand::Integer { value, .. } => value.bits(),
                proverb_erase::Operand::Bool(b) => u128::from(*b),
                proverb_erase::Operand::Char(n) => u128::from(*n),
                proverb_erase::Operand::Unit => 0,
                _ => return Err("unsupported native static initializer".into()),
            };
            bytes[i * stride..(i + 1) * stride].copy_from_slice(&bits.to_le_bytes()[..stride]);
        }
        let mut data = DataDescription::new();
        data.define(bytes.into_boxed_slice());
        data.set_align(u64::from(layout.align));
        module.define_data(id, &data).map_err(|e| e.to_string())?;
    }
    let shared = Shared {
        p,
        type_ids: &program.type_ids,
        layouts,
        functions: &functions,
        addresses: &addresses,
        imports: &imports,
        messages: &messages,
        abort: &abort,
        statics: &statics,
        bindings: &prepared.options().bindings,
        target: module.target_config(),
    };
    let compile = |index: usize| -> Result<_> {
        let started = Instant::now();
        let job = &jobs[index];
        let mut context = Context::new();
        context.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, job.decl.id.as_u32()),
            job.decl.abi.sig.clone(),
        );
        lower::function(&mut context.func, &shared, job)?;
        if test_runtime {
            for callee in context.func.dfg.ext_funcs.values_mut() {
                if matches!(
                    callee.name,
                    ir::ExternalName::LibCall(
                        ir::LibCall::Memcpy | ir::LibCall::Memmove | ir::LibCall::Memset
                    )
                ) {
                    // The frontend helpers declare these as arbitrary libc
                    // imports. Here they bind to the nearby test launcher.
                    callee.colocated = true;
                }
            }
        }
        let text = native.retain_ir.then(|| context.func.display().to_string());
        let lower_work_ms = started.elapsed().as_secs_f64() * 1000.0;
        let started = Instant::now();
        let reused = if let Some(cache) = cache {
            context
                .compile_with_cache(
                    module.isa(),
                    &mut Stencils(cache, job.kind.cache_slot(p)),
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
            .map(|r| {
                let mut relocation = ModuleReloc::from_mach_reloc(r, &context.func, job.decl.id);
                use cranelift_codegen::binemit::Reloc;
                if test_runtime && relocation.kind == Reloc::X86CallPCRel4 {
                    // A hosted fallback can route direct calls to functions
                    // supplied by shared libraries through the platform PLT.
                    // Address-taking relocations keep the data PC32 kind.
                    relocation.kind = Reloc::X86CallPLTRel4;
                }
                relocation
            })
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
    };
    let results = if part.is_some() && rayon::current_thread_index().is_some() {
        use rayon::prelude::*;
        (0..jobs.len()).into_par_iter().map(compile).collect()
    } else {
        map_items(jobs.len(), prepared.options().threads, compile)
    };
    let lower_compile_ms = started.elapsed().as_secs_f64() * 1000.0;
    let started = Instant::now();
    // The v1 index covers user-symbol relocations in code. Initializers above
    // contain only scalar bytes. Other relocation producers use the object path.
    let mut import_index = stable_symbols.then(BTreeSet::new);
    let mut texts = String::new();
    let mut reused_functions = 0;
    let mut lower_work_ms = 0.0;
    let mut compile_work_ms = 0.0;
    for (job, result) in jobs.iter().zip(results) {
        let (alignment, bytes, relocs, text, reused, lowering, compiling) = result?;
        if let Some(imports) = import_index.as_mut() {
            for reloc in &relocs {
                use cranelift_module::ModuleRelocTarget;
                let (name, linkage) = match reloc.name {
                    ModuleRelocTarget::User {
                        namespace: 0,
                        index,
                    } => {
                        let decl = module
                            .declarations()
                            .get_function_decl(FuncId::from_u32(index));
                        (&decl.name, decl.linkage)
                    }
                    ModuleRelocTarget::User {
                        namespace: 1,
                        index,
                    } => {
                        let decl = module.declarations().get_data_decl(DataId::from_u32(index));
                        (&decl.name, decl.linkage)
                    }
                    ModuleRelocTarget::FunctionOffset(_, _) => continue,
                    _ => {
                        import_index = None;
                        break;
                    }
                };
                if linkage == NativeLinkage::Import {
                    if let Some(name) = name {
                        imports.insert(name.clone());
                    } else {
                        import_index = None;
                        break;
                    }
                }
            }
        }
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
    let mut product = module.finish();
    for (canonical, body) in aliases {
        let body = product.object.symbol(product.function_symbol(body));
        let (section, value, size) = (body.section, body.value, body.size);
        let id = product.function_symbol(canonical);
        let canonical = product.object.symbol_mut(id);
        canonical.section = section;
        canonical.value = value;
        canonical.size = size;
        canonical.scope = cranelift_object::object::SymbolScope::Linkage;
    }
    if stable_symbols && let Some(id) = part.and_then(|p| p.module_id) {
        use cranelift_object::object;
        let index = product.object.add_section(
            Vec::new(),
            b".proverb.module.v1".to_vec(),
            object::SectionKind::Other,
        );
        product.object.append_section_data(index, &id, 1);
        if let Some(imports) = import_index {
            let mut bytes = Vec::new();
            for name in imports {
                bytes.extend_from_slice(name.as_bytes());
                bytes.push(0);
            }
            let section = product.object.add_section(
                Vec::new(),
                b".proverb.imports.v1".to_vec(),
                object::SectionKind::Other,
            );
            product.object.append_section_data(section, &bytes, 1);
        }
    }
    let object = product.emit().map_err(|e| e.to_string())?;
    Ok(Output {
        object,
        ir: native.retain_ir.then_some(texts),
        target,
        lower_compile_ms,
        lower_work_ms,
        compile_work_ms,
        object_ms: started.elapsed().as_secs_f64() * 1000.0,
        reused_functions,
        compiled_functions: jobs.len() - reused_functions,
    })
}
