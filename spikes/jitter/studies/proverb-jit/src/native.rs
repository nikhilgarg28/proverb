// Private backend interface matching Proverb 4c7bf5e. The referenced files
// are compiled unchanged. This standalone experiment never writes the checkout.
#[path = "../../proverb/compiler/crates/backend_cranelift/src/lower.rs"]
mod lower;
use crate::{
    abi::{self, Abi},
    check::Snapshot,
    layout::{self, Layout},
};
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData,
    types::{I32, I64},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, default_libcall_names};
use proverb_codegen::{Binding, Reference, Result};
use proverb_erase::{Program, Type, TypeId};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, HashMap},
    rc::Rc,
    time::{Duration, Instant},
};
#[derive(Clone)]
struct Decl {
    id: FuncId,
    abi: Abi,
    local: bool,
}
#[derive(Clone, Copy)]
#[allow(dead_code)]
enum Kind {
    Core(usize),
    Trusted(usize),
    Export(usize),
    Entry(usize),
}
struct Job {
    decl: Decl,
    kind: Kind,
}
struct Imports {
    fputs: Decl,
    abort: Decl,
    malloc: Decl,
    free: Decl,
    wide_div_rem: Option<[Decl; 4]>,
    external: BTreeMap<usize, Decl>,
}
struct Shared<'a> {
    p: &'a Program,
    type_ids: HashMap<&'a Type, TypeId>,
    layouts: &'a [Layout],
    functions: &'a [Option<Decl>],
    imports: &'a Imports,
    messages: &'a [(DataId, usize)],
    stderr: DataId,
    statics: &'a [Option<DataId>],
    bindings: &'a BTreeMap<String, Binding>,
    target: cranelift_codegen::isa::TargetFrontendConfig,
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
];

type Ptr = *const u8;
#[derive(Default, Debug)]
pub struct Stats {
    pub compiled: Vec<String>,
    pub stubs: usize,
    pub lowering: Duration,
    pub codegen: Duration,
    pub stub_time: Duration,
    pub misses: usize,
    pub ready: usize,
}

struct Compiler {
    module: JITModule,
    imports: Imports,
    messages: Vec<(DataId, usize)>,
    stderr: DataId,
    layouts: Vec<Layout>,
    stubs: Vec<Option<Decl>>,
    cache: Vec<HashMap<Vec<u8>, Ptr>>,
    stats: Stats,
}

fn runtime_imports(m: &mut JITModule) -> Result<(Imports, DataId, Vec<(DataId, usize)>)> {
    let mut import = |name: &str, args: &[ir::Type], ret: Option<ir::Type>| -> Result<Decl> {
        let mut sig = m.make_signature();
        sig.params.extend(args.iter().copied().map(AbiParam::new));
        sig.returns.extend(ret.map(AbiParam::new));
        let id = m
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|e| e.to_string())?;
        let abi = Abi {
            sig,
            args: args.iter().copied().map(abi::Pass::Scalar).collect(),
            result: ret.map_or(abi::Pass::Void, abi::Pass::Scalar),
            sret: false,
        };
        Ok(Decl {
            id,
            abi,
            local: false,
        })
    };
    let imports = Imports {
        fputs: import("fputs", &[I64, I64], Some(I32))?,
        abort: import("abort", &[], None)?,
        malloc: import("malloc", &[I64], Some(I64))?,
        free: import("free", &[I64], None)?,
        wide_div_rem: None,
        external: BTreeMap::new(),
    };
    let stderr = m
        .declare_data("stderr", Linkage::Import, false, false)
        .map_err(|e| e.to_string())?;
    let mut messages = vec![];
    for msg in MESSAGES {
        let id = m
            .declare_anonymous_data(false, false)
            .map_err(|e| e.to_string())?;
        let mut data = DataDescription::new();
        data.define(msg.bytes().chain([0]).collect());
        m.define_data(id, &data).map_err(|e| e.to_string())?;
        messages.push((id, msg.len()));
    }
    Ok((imports, stderr, messages))
}

// Boxed for stable addresses embedded into stubs. The JIT and active program
// are single-threaded. No RefCell guard survives a call into generated code.
pub struct Engine {
    active: RefCell<Rc<Snapshot>>,
    slots: Vec<Cell<Ptr>>,
    compiler: RefCell<Option<Compiler>>,
}
impl Drop for Engine {
    fn drop(&mut self) {
        if let Some(c) = self.compiler.get_mut().take() {
            // None of the entry points escape the engine. All calls are synchronous.
            unsafe { c.module.free_memory() }
        }
    }
}
impl Engine {
    pub fn new(image: Rc<Snapshot>) -> Result<Box<Self>> {
        let p = image.program();
        let n = p.functions.len();
        let builder = JITBuilder::with_flags(
            &[
                ("enable_verifier", "true"),
                ("opt_level", "none"),
                ("preserve_frame_pointers", "true"),
                ("unwind_info", "false"),
            ],
            default_libcall_names(),
        )
        .map_err(|e| e.to_string())?;
        let mut module = JITModule::new(builder);
        let (imports, stderr, messages) = runtime_imports(&mut module)?;
        let compiler = Compiler {
            module,
            imports,
            stderr,
            messages,
            layouts: layout::layouts(p)?,
            stubs: vec![None; n],
            cache: vec![HashMap::new(); n],
            stats: Stats::default(),
        };
        Ok(Box::new(Self {
            active: RefCell::new(image),
            slots: vec![Cell::new(std::ptr::null()); n],
            compiler: RefCell::new(Some(compiler)),
        }))
    }

    pub fn compatible(&self, image: &Snapshot) -> bool {
        self.active.borrow().compatible(image)
    }
    pub fn current(&self, image: &Rc<Snapshot>) -> bool {
        Rc::ptr_eq(&self.active.borrow(), image)
    }
    pub fn run(&self, image: Rc<Snapshot>, priorities: &[usize]) -> Result<(u32, Stats)> {
        if !self.current(&image) {
            if !self.compatible(&image) {
                return Err("incompatible snapshot".into());
            }
            let guard = self.compiler.borrow();
            let c = guard.as_ref().unwrap();
            for (i, slot) in self.slots.iter().enumerate() {
                slot.set(
                    c.cache[i]
                        .get(&image.keys[i])
                        .copied()
                        .unwrap_or(std::ptr::null()),
                );
            }
            self.active.replace(image.clone());
        }
        let ready = self.slots.iter().filter(|s| !s.get().is_null()).count();
        self.compiler.borrow_mut().as_mut().unwrap().stats = Stats {
            ready,
            ..Default::default()
        };
        for &id in priorities {
            self.ensure(id)?;
        }
        let id = image.entry();
        let entry = self.ensure(id)?;
        let p = image.program();
        // EntrySource validated the original main. The private ABI returns
        // either nothing or a full u32. No process exit-code truncation.
        let result = unsafe {
            match p.types[p.functions[id].result.0] {
                Type::Unit => {
                    std::mem::transmute::<Ptr, extern "C" fn()>(entry)();
                    0
                }
                Type::U32 => std::mem::transmute::<Ptr, extern "C" fn() -> u32>(entry)(),
                _ => return Err("unexpected entry type".into()),
            }
        };
        Ok((
            result,
            std::mem::take(&mut self.compiler.borrow_mut().as_mut().unwrap().stats),
        ))
    }
    fn ensure(&self, id: usize) -> Result<Ptr> {
        let slot = &self.slots[id];
        if !slot.get().is_null() {
            return Ok(slot.get());
        }
        let image = self.active.borrow();
        let mut guard = self.compiler.borrow_mut();
        let c = guard.as_mut().unwrap();
        let addr = c.compile(self, image.program(), id)?;
        c.cache[id].insert(image.keys[id].clone(), addr);
        slot.set(addr);
        Ok(addr)
    }
}

// Only the missing-target branch enters Rust. Never unwind across a JIT frame.
unsafe extern "C" fn resolve(engine: *const Engine, id: usize) -> Ptr {
    let engine = unsafe { &*engine };
    engine.compiler.borrow_mut().as_mut().unwrap().stats.misses += 1;
    engine.ensure(id).unwrap_or_else(|err| {
        eprintln!("JIT failed during lazy compilation: {err}");
        std::process::abort()
    })
}
impl Compiler {
    fn stub(&mut self, engine: &Engine, p: &Program, id: usize) -> Result<()> {
        if self.stubs[id].is_some() {
            return Ok(());
        }
        let start = Instant::now();
        let abi = Abi::internal(p, &p.functions[id]);
        let m = &mut self.module;
        let stub = m
            .declare_anonymous_function(&abi.sig)
            .map_err(|e| e.to_string())?;
        let mut ctx = m.make_context();
        ctx.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, stub.as_u32()),
            abi.sig.clone(),
        );
        let mut fb = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb);
        let entry = b.create_block();
        let cold = b.create_block();
        let dispatch = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.append_block_param(dispatch, I64);
        b.switch_to_block(entry);
        let args = b.block_params(entry).to_vec();
        let slot = b.ins().iconst(I64, engine.slots[id].as_ptr() as i64);
        let target = b.ins().load(I64, MemFlagsData::new(), slot, 0);
        b.ins().brif(target, dispatch, &[target.into()], cold, &[]);
        b.switch_to_block(cold);
        b.set_cold_block(cold);
        let mut sig = m.make_signature();
        sig.params.extend([AbiParam::new(I64), AbiParam::new(I64)]);
        sig.returns.push(AbiParam::new(I64));
        let sig = b.import_signature(sig);
        let resolver = b.ins().iconst(I64, resolve as *const () as i64);
        let rt = b.ins().iconst(I64, engine as *const Engine as i64);
        let index = b.ins().iconst(I64, id as i64);
        let call = b.ins().call_indirect(sig, resolver, &[rt, index]);
        let address = b.inst_results(call)[0];
        b.ins().jump(dispatch, &[address.into()]);
        b.switch_to_block(dispatch);
        let address = b.block_params(dispatch)[0];
        let sig = b.import_signature(abi.sig.clone());
        let call = b.ins().call_indirect(sig, address, &args);
        let results = b.inst_results(call).to_vec();
        b.ins().return_(&results);
        b.seal_all_blocks();
        b.finalize(m.target_config());
        m.define_function(stub, &mut ctx)
            .map_err(|e| e.to_string())?;
        self.stubs[id] = Some(Decl {
            id: stub,
            abi,
            local: false,
        });
        self.stats.stubs += 1;
        self.stats.stub_time += start.elapsed();
        Ok(())
    }

    fn compile(&mut self, engine: &Engine, p: &Program, id: usize) -> Result<Ptr> {
        let f = &p.functions[id];
        let mut callees = vec![];
        proverb_codegen::references(f, |r| {
            if let Reference::Function(i) = r {
                callees.push(i)
            }
        });
        for i in callees {
            self.stub(engine, p, i)?;
        }
        let start = Instant::now();
        let m = &mut self.module;
        let abi = Abi::internal(p, f);
        let fresh = m
            .declare_anonymous_function(&abi.sig)
            .map_err(|e| e.to_string())?;
        let mut ctx = m.make_context();
        ctx.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, fresh.as_u32()),
            abi.sig.clone(),
        );
        let job = Job {
            decl: Decl {
                id: fresh,
                abi,
                local: false,
            },
            kind: Kind::Core(id),
        };
        let shared = Shared {
            p,
            type_ids: p
                .types
                .iter()
                .enumerate()
                .map(|(i, t)| (t, TypeId(i)))
                .collect(),
            layouts: &self.layouts,
            functions: &self.stubs,
            imports: &self.imports,
            messages: &self.messages,
            stderr: self.stderr,
            statics: &[],
            bindings: &BTreeMap::new(),
            target: m.target_config(),
        };
        lower::function(&mut ctx.func, &shared, &job)?;
        self.stats.lowering += start.elapsed();
        let start = Instant::now();
        m.define_function(fresh, &mut ctx)
            .map_err(|e| e.to_string())?;
        m.finalize_definitions().map_err(|e| e.to_string())?;
        let address = m.get_finalized_function(fresh);
        self.stats.codegen += start.elapsed();
        self.stats.compiled.push(f.name.clone());
        Ok(address)
    }
}
