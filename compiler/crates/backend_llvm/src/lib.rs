//! Direct lowering of verified runtime IR to LLVM, with checked arithmetic.
mod abi;
mod llvm;
mod loops;
mod lower;
pub use llvm::llvm_major;
use proverb_codegen::{
    AsmFrame, Options, Prepared, Result,
    c_call::Convention,
    native_layout::{StaticPart, layouts, static_parts},
};
use proverb_erase::*;
use std::fmt::Write as _;
use std::{
    collections::{BTreeMap, HashMap},
    time::Instant,
};

#[derive(Clone, Debug, Default)]
pub struct NativeOptions {
    pub optimize: bool,
    pub retain_ir: bool,
    pub cpu: TargetCpu,
}

/// What LLVM and the C library call the parts of a platform.
struct Host {
    triple: &'static str,
    /// The start of the names of LLVM's functions for the processor.
    family: &'static str,
    /// The oldest processor that a build is for unless it names another.
    baseline: TargetCpu,
    /// The variable that C's `stderr` is.
    stderr: &'static str,
}
/// That of the machine this runs on, if this backend knows it.
const HOST: Option<Host> = match Convention::host() {
    Some(Convention::X86_64) => Some(Host {
        triple: "x86_64-unknown-linux-gnu",
        family: "X86",
        baseline: TargetCpu::X86_64,
        stderr: "stderr",
    }),
    Some(Convention::Arm64) => Some(Host {
        triple: "aarch64-unknown-linux-gnu",
        family: "AArch64",
        baseline: TargetCpu::Arm64,
        stderr: "stderr",
    }),
    // The oldest system and processor of Apple's own with this architecture.
    Some(Convention::AppleArm64) => Some(Host {
        triple: "arm64-apple-macosx11.0.0",
        family: "AArch64",
        baseline: TargetCpu::AppleM1,
        stderr: "__stderrp",
    }),
    None => None,
};
fn host() -> Result<&'static Host> {
    HOST.as_ref().ok_or_else(|| {
        "the LLVM backend supports Linux on x86-64 and 64-bit ARM, and macOS on Apple silicon; use the C backend on this host".into()
    })
}

/// The processors that the object may run on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetCpu {
    /// Every x86-64 processor.
    X86_64,
    X86_64V2,
    X86_64V3,
    X86_64V4,
    /// Every 64-bit ARM processor.
    Arm64,
    /// Every one of Apple's for macOS.
    AppleM1,
    /// This machine, with every feature LLVM finds on it.
    Native,
}
/// Every processor that this machine's system runs on.
impl Default for TargetCpu {
    fn default() -> Self {
        HOST.as_ref().map_or(Self::Native, |host| host.baseline)
    }
}
impl TargetCpu {
    const ALL: [Self; 7] = [
        Self::X86_64,
        Self::X86_64V2,
        Self::X86_64V3,
        Self::X86_64V4,
        Self::Arm64,
        Self::AppleM1,
        Self::Native,
    ];
    pub fn name(self) -> &'static str {
        match self {
            Self::X86_64 => "x86-64",
            Self::X86_64V2 => "x86-64-v2",
            Self::X86_64V3 => "x86-64-v3",
            Self::X86_64V4 => "x86-64-v4",
            Self::Arm64 => "generic",
            Self::AppleM1 => "apple-m1",
            Self::Native => "native",
        }
    }
}
impl std::str::FromStr for TargetCpu {
    type Err = String;
    fn from_str(name: &str) -> Result<Self> {
        let cpu = Self::ALL.into_iter().find(|cpu| cpu.name() == name);
        cpu.ok_or_else(|| {
            let names = Self::ALL.map(Self::name).join(", ");
            format!("unknown target CPU {name:?}; use one of {names}")
        })
    }
}
pub struct Output {
    pub object: Vec<u8>,
    /// Verified, optimized LLVM IR (O0 in the development profile).
    pub ir: Option<String>,
    pub target: String,
    pub lower_ms: f64,
    pub verify_ms: f64,
    pub optimize_ms: f64,
    pub object_ms: f64,
}
pub fn emit(p: &Program, options: &Options, native: &NativeOptions) -> Result<Output> {
    emit_prepared(&Prepared::new(p, options)?, native)
}
pub fn emit_prepared(prepared: &Prepared<'_>, native: &NativeOptions) -> Result<Output> {
    emit_impl(prepared, native, None)
}
pub fn emit_executable_prepared(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: proverb_codegen::Entry<'_>,
) -> Result<Output> {
    entry.check_program(prepared.program())?;
    emit_impl(prepared, native, Some(entry.function()))
}
/// What the executable's entry and the named exports reach. A release build
/// lowers nothing else. Development keeps every body, so that all of its LLVM
/// IR can be inspected. The caller has prepared the whole program, so this
/// leaves no body or binding unchecked.
fn reachable<'p>(prepared: &Prepared<'p>, entry: Option<usize>) -> Result<Prepared<'p>> {
    let functions = prepared.program().functions.iter().enumerate();
    let exports = functions.filter_map(|(id, f)| {
        (f.body.is_some() && matches!(f.linkage, Linkage::Export(_))).then_some(id)
    });
    let roots = exports.chain(entry).collect::<Vec<_>>();
    Prepared::for_roots(prepared.interface(), prepared.options(), &roots).map_err(|e| e.to_string())
}
/// An object with the function of each of these asm blocks
/// (`proverb_codegen::asm_blocks`), for a backend that has no assembler.
pub fn emit_asm(blocks: &BTreeMap<String, AsmFrame<'_>>) -> Result<Vec<u8>> {
    let host = host()?;
    let mut ir = format!("target triple = \"{}\"\n", host.triple);
    ir.push_str("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n");
    for (symbol, frame) in blocks {
        ir.push_str(&lower::asm_function(symbol, frame));
    }
    Ok(llvm::compile(&ir, false, false, TargetCpu::default())?.object)
}

/// System threads. A thread's function takes and gives one pointer, in a
/// register each. What stands for the thread is its `pthread_t`, which is
/// never null.
const THREADS: &str = r#"declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(ptr, ptr)
define internal ptr @pv_thread_enter(ptr %job) {
  %run = load ptr, ptr %job, align 8
  %at = getelementptr i8, ptr %job, i64 8
  %arg = load ptr, ptr %at, align 8
  call void @free(ptr %job)
  %result = call swiftcc ptr %run(ptr %arg)
  call void @pv_thread_ends()
  ret ptr %result
}
define internal ptr @pv_thread_start(ptr %run, ptr %arg) {
  %thread = alloca ptr, align 8
  %job = call ptr @malloc(i64 16)
  %none = icmp eq ptr %job, null
  br i1 %none, label %fail, label %start
start:
  store ptr %run, ptr %job, align 8
  %at = getelementptr i8, ptr %job, i64 8
  store ptr %arg, ptr %at, align 8
  %error = call i32 @pthread_create(ptr %thread, ptr null, ptr @pv_thread_enter, ptr %job)
  %started = icmp eq i32 %error, 0
  br i1 %started, label %done, label %refused
done:
  %handle = load ptr, ptr %thread, align 8
  ret ptr %handle
refused:
  call void @free(ptr %job)
  br label %fail
fail:
  ret ptr null
}
define internal ptr @pv_thread_join(ptr %thread) {
  %result = alloca ptr, align 8
  %error = call i32 @pthread_join(ptr %thread, ptr %result)
  %joined = icmp eq i32 %error, 0
  br i1 %joined, label %done, label %fail
done:
  %given = load ptr, ptr %result, align 8
  ret ptr %given
fail:
  call void @abort()
  unreachable
}
"#;

fn emit_impl(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: Option<usize>,
) -> Result<Output> {
    let host = host()?;
    let start = Instant::now();
    let p = prepared.program();
    if p.target
        .is_some_and(|t| t != proverb_target::Target::host())
    {
        return Err("core target assumptions do not match the LLVM backend; use C emission with a matching target toolchain".into());
    }
    let layouts = layouts(p)?;
    let mut ir = format!(
        "target triple = \"{}\"\n@{} = external global ptr\n",
        host.triple, host.stderr
    );
    ir.push_str(
        "\
declare i32 @fputs(ptr, ptr)\n\
declare void @abort() noreturn\n\
declare ptr @malloc(i64)\n\
declare void @free(ptr)\n\
declare ptr @aligned_alloc(i64, i64)\n\
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)\n\
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)\n\
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)\n\
declare void @llvm.assume(i1)\n\
declare void @llvm.lifetime.start.p0(i64, ptr)\n\
declare void @llvm.lifetime.end.p0(i64, ptr)\n\
declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32)\n\
declare { i32, i1 } @llvm.usub.with.overflow.i32(i32, i32)\n\
declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32)\n",
    );
    // The one path that reports a failed check. It is out of line and cold, so
    // that a check costs the function that holds it one call, and small
    // functions with checks are still inlined.
    writeln!(
        ir,
        "define internal void @pv_abort(ptr %message) cold noinline noreturn nounwind {{
  %stream = load ptr, ptr @{}
  call i32 @fputs(ptr %message, ptr %stream)
  call void @abort()
  unreachable
}}",
        host.stderr
    )
    .unwrap();
    for bits in [8, 16, 32, 64, 128] {
        for sign in ["s", "u"] {
            if bits == 32 && sign == "u" {
                continue;
            }
            for op in ["add", "sub", "mul"] {
                writeln!(ir, "declare {{ i{bits}, i1 }} @llvm.{sign}{op}.with.overflow.i{bits}(i{bits}, i{bits})").unwrap();
            }
        }
        // Bit counts (`ops.int.bit-methods`).
        writeln!(ir, "declare i{bits} @llvm.ctpop.i{bits}(i{bits})").unwrap();
        writeln!(ir, "declare i{bits} @llvm.ctlz.i{bits}(i{bits}, i1)").unwrap();
        writeln!(ir, "declare i{bits} @llvm.cttz.i{bits}(i{bits}, i1)").unwrap();
    }
    // Intern foreign declarations by symbol: several checked bindings may name
    // the same C implementation, including a definition exported by this module.
    let mut declarations = BTreeMap::from([
        ("fputs".to_string(), "i32 (ptr, ptr)".to_string()),
        ("abort".to_string(), "void ()".to_string()),
        ("malloc".to_string(), "ptr (i64)".to_string()),
        ("free".to_string(), "void (ptr)".to_string()),
        ("aligned_alloc".to_string(), "ptr (i64, i64)".to_string()),
    ]);
    for (id, f) in p.functions.iter().enumerate() {
        if f.body.is_some()
            && let Linkage::Export(symbol) = &f.linkage
        {
            let abi = abi::Abi::function(p, &layouts, id, true);
            declarations.insert(
                symbol.clone(),
                format!("{} ({})", abi.ret(), abi.params().join(", ")),
            );
        }
    }
    for &id in prepared.called() {
        let f = &p.functions[id];
        if f.body.is_none()
            && let Some(proverb_codegen::Binding::External(symbol)) =
                prepared.options().bindings.get(&f.name)
        {
            let abi = abi::Abi::function(p, &layouts, id, true);
            let signature = format!("{} ({})", abi.ret(), abi.params().join(", "));
            if let Some(previous) = declarations.get(symbol) {
                if previous != &signature {
                    return Err(format!(
                        "{}: external symbol {symbol} has conflicting ABI signatures",
                        f.name
                    ));
                }
            } else {
                declarations.insert(symbol.clone(), signature);
                ir.push_str(&format!(
                    "declare {} @{symbol}({})\n",
                    abi.ret(),
                    abi.params().join(", ")
                ));
            }
        }
    }
    let reached;
    let prepared = if native.optimize {
        reached = reachable(prepared, entry)?;
        &reached
    } else {
        prepared
    };
    for (id, s) in p.statics.iter().enumerate() {
        if !prepared.emits_static(id) {
            continue;
        }
        let l = &layouts[s.ty.0];
        let mut bytes = vec![0u8; l.size as usize];
        // The addresses of functions (a member table) and of other statics
        // split the bytes into a packed struct of byte runs and pointers.
        let mut addresses = vec![];
        let visit = |at: u32, part: StaticPart<'_>| {
            let at = at as usize;
            let (v, size) = match part {
                StaticPart::Tag { value: v, bytes: n } => {
                    bytes[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
                    return Ok(());
                }
                StaticPart::Address(id) => {
                    addresses.push((at, format!("@pv_s{id}")));
                    return Ok(());
                }
                StaticPart::Length(v) => (v, 8),
                StaticPart::Scalar(ty, v) => (v, layouts[ty.0].size as usize),
            };
            let bits = match v {
                Operand::U32(n) => u128::from(*n),
                Operand::Integer { value, .. } => value.bits(),
                Operand::Bool(b) => u128::from(*b),
                Operand::Char(n) => u128::from(*n),
                Operand::Unit => 0,
                // A witness in a member table.
                Operand::SizeOf(t) => u128::from(layouts[t.0].size),
                Operand::OffsetOf(t, i) => u128::from(layouts[t.0].fields[*i]),
                Operand::AlignOf(t) => u128::from(layouts[t.0].align),
                Operand::SpareOf(t, part) => layouts[t.0].spare(*part).into(),
                Operand::EnumOf(t, i) => {
                    let order = p.target.unwrap_or_default().endian;
                    layouts[t.0].enum_word(*i, order).into()
                }
                Operand::Function(f) => {
                    addresses.push((at, format!("@pv_f{f}")));
                    return Ok(());
                }
                _ => return Err("unsupported LLVM static initializer".into()),
            };
            bytes[at..at + size].copy_from_slice(&bits.to_le_bytes()[..size]);
            Ok(())
        };
        static_parts(p, s, |t| layouts.get(t.0), visit)?;
        let run = |b: &[u8]| {
            (
                format!("[{} x i8]", b.len()),
                format!(
                    "c\"{}\"",
                    b.iter().map(|b| format!("\\{b:02X}")).collect::<String>()
                ),
            )
        };
        let mut fields: Vec<(String, String)> = vec![];
        let mut at = 0;
        for (off, address) in addresses {
            if off > at {
                fields.push(run(&bytes[at..off]));
            }
            fields.push(("ptr".into(), address));
            at = off + 8;
        }
        if at < bytes.len() || fields.is_empty() {
            fields.push(run(&bytes[at..]));
        }
        let types = fields
            .iter()
            .map(|(t, _)| t.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let values = fields
            .iter()
            .map(|(t, v)| format!("{t} {v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let kind = if p.writes_static(s) {
            "global"
        } else {
            "constant"
        };
        ir.push_str(&format!(
            "@pv_s{id} = internal {kind} <{{ {types} }}> <{{ {values} }}>, align {}\n",
            l.align
        ));
    }
    if p.uses_slot_stack() {
        // The slot stack (W5 of issues/witness-table-dictionaries.md).
        ir.push_str(&format!(
            "@pv_slot_base = internal thread_local global ptr null, align 8
@pv_slot_top = internal thread_local global i64 0, align 8
define internal i64 @pv_slot_mark() {{
  %base = load ptr, ptr @pv_slot_base, align 8
  %none = icmp eq ptr %base, null
  br i1 %none, label %make, label %have
make:
  %made = call ptr @malloc(i64 {})
  %failed = icmp eq ptr %made, null
  br i1 %failed, label %fail, label %keep
fail:
  call void @abort()
  unreachable
keep:
  store ptr %made, ptr @pv_slot_base, align 8
  br label %have
have:
  %top = load i64, ptr @pv_slot_top, align 8
  ret i64 %top
}}
",
            proverb_erase::SLOT_STACK_BYTES,
        ));
    }
    if p.uses_waits() {
        lower::declare_waits(&mut ir);
    }
    if p.uses_threads() {
        ir.push_str(THREADS);
        // A thread frees the slot stack that it used.
        ir.push_str(match p.uses_slot_stack() {
            true => {
                "define internal void @pv_thread_ends() {
  %base = load ptr, ptr @pv_slot_base, align 8
  call void @free(ptr %base)
  ret void
}
"
            }
            false => "define internal void @pv_thread_ends() { ret void }\n",
        });
    }
    for (id, message) in MESSAGES.iter().enumerate() {
        ir.push_str(&format!(
            "@pv_message{id} = private constant [{} x i8] c\"{}\"\n",
            message.len() + 1,
            message
                .bytes()
                .chain([0])
                .map(|b| format!("\\{b:02X}"))
                .collect::<String>()
        ));
    }
    let type_ids = p
        .types
        .iter()
        .enumerate()
        .map(|(i, t)| (t, TypeId(i)))
        .collect::<HashMap<_, _>>();
    let ids = prepared.emitted_functions().collect::<Vec<_>>();
    // LLVM 19 cannot be told that a slice of any length is readable.
    let readable = if llvm_major()? >= 23 {
        loops::reach_loops(p, &ids)
    } else {
        vec![false; p.functions.len()]
    };
    let results = map_items(ids.len(), prepared.options().threads, |i| {
        lower::function(
            prepared,
            &layouts,
            &type_ids,
            readable[ids[i]],
            native.optimize,
            ids[i],
        )
    });
    for result in results {
        ir.push_str(&result?);
    }
    if let Some(id) = entry {
        let ret = abi::scalar(p, p.functions[id].result);
        let convention = abi::CONVENTION;
        if let Some(ret) = ret {
            ir.push_str(&format!("define i32 @main() {{\n %r = call {convention}{ret} @pv_f{id}()\n %status = and i32 %r, 255\n ret i32 %status\n}}\n"));
        } else {
            ir.push_str(&format!(
                "define i32 @main() {{\n call {convention}void @pv_f{id}()\n ret i32 0\n}}\n"
            ));
        }
    }
    // The values of a loaded `bool`, 0 and 1: a range excludes its end.
    ir.push_str("!0 = !{i8 0, i8 2}\n");
    let lower_ms = start.elapsed().as_secs_f64() * 1000.0;
    let out = llvm::compile(&ir, native.optimize, native.retain_ir, native.cpu)?;
    Ok(Output {
        object: out.object,
        ir: out.ir,
        target: host.triple.into(),
        lower_ms,
        verify_ms: out.verify_ms,
        optimize_ms: out.optimize_ms,
        object_ms: out.object_ms,
    })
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
    "proverb: integer division by zero\n",
    "proverb: integer division overflow\n",
    "proverb: integer negation overflow\n",
    "proverb: integer conversion overflow\n",
    "proverb: integer shift overflow\n",
    "proverb: negative shift count\n",
    "proverb: slot stack overflow\n",
    "proverb: a slice from foreign code has more bytes than any object can\n",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_release_build_reaches_the_entry_the_exports_and_their_callees() {
        let function = |name: &str, linkage, value: Value| Function {
            name: name.into(),
            linkage,
            params: vec![],
            result: TypeId(0),
            locals: vec![Local {
                name: "x".into(),
                ty: TypeId(0),
            }],
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(Place::local(LocalId(0)), value),
                Stmt::Return(Operand::Read(Place::local(LocalId(0)))),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
        };
        let zero = || Value::Use(Operand::U32(0));
        let program = Program {
            types: vec![Type::U32, Type::Bool, Type::Unit],
            functions: vec![
                function("unused", Linkage::C, zero()),
                function("export", Linkage::Export("export".into()), zero()),
                function("entry", Linkage::Internal, Value::Call(3, vec![])),
                function("callee", Linkage::Internal, zero()),
            ]
            .into(),
            ..Program::default()
        };
        let options = Options::default();
        let prepared = Prepared::new(&program, &options).unwrap();
        let ids = |entry| {
            reachable(&prepared, entry)
                .unwrap()
                .emitted_functions()
                .collect::<Vec<_>>()
        };
        assert_eq!(ids(None), [1]);
        assert_eq!(ids(Some(2)), [1, 2, 3]);
    }
}
