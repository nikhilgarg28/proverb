//! Direct lowering of verified runtime IR to LLVM, with checked arithmetic.
mod abi;
mod facts;
mod llvm;
pub use llvm::llvm_major_version;
mod lower;
mod tuning;
use proverb_codegen::packed::Policy;
use proverb_codegen::{Options, Prepared, Result, native_layout::layouts};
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
}

/// Native includes feature overrides reported by LLVM, including facilities
/// disabled by a hypervisor. The default requires only baseline x86-64.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TargetCpu {
    #[default]
    X86_64,
    V2,
    V3,
    V4,
    Native,
}

impl std::str::FromStr for TargetCpu {
    type Err = String;
    fn from_str(cpu: &str) -> Result<Self> {
        match cpu {
            "x86-64" => Ok(Self::X86_64),
            "x86-64-v2" => Ok(Self::V2),
            "x86-64-v3" => Ok(Self::V3),
            "x86-64-v4" => Ok(Self::V4),
            "native" => Ok(Self::Native),
            _ => Err(format!(
                "unknown target CPU {cpu:?}. Use x86-64, x86-64-v2, x86-64-v3, x86-64-v4 or native"
            )),
        }
    }
}

pub struct Output {
    pub object: Vec<u8>,
    /// Verified, optimized LLVM IR (O0 in the development profile).
    pub ir: Option<String>,
    pub target: String,
    pub lower_ms: f64,
    /// Summed worker time inside lowering, including lookups and selection.
    pub analysis_ms: f64,
    /// Worker time for packing or a hit in the verified image.
    pub packing_ms: f64,
    pub verify_ms: f64,
    pub optimize_ms: f64,
    pub object_ms: f64,
}
pub fn emit(p: &Program, options: &Options, native: &NativeOptions) -> Result<Output> {
    emit_prepared(&Prepared::new(p, options)?, native)
}
pub fn emit_prepared(prepared: &Prepared<'_>, native: &NativeOptions) -> Result<Output> {
    emit_for_cpu(prepared, native, None, TargetCpu::default())
}
pub fn emit_executable_prepared(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: proverb_codegen::Entry<'_>,
) -> Result<Output> {
    emit_for_cpu(prepared, native, Some(entry), TargetCpu::default())
}
pub fn emit_for_cpu(
    prepared: &Prepared<'_>,
    native: &NativeOptions,
    entry: Option<proverb_codegen::Entry<'_>>,
    cpu: TargetCpu,
) -> Result<Output> {
    let entry = if let Some(e) = entry {
        e.check_program(prepared.program())?;
        Some(e.function())
    } else {
        None
    };
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("the LLVM backend currently supports Linux x86-64 hosts only; use the C backend on this host".into());
    }
    let start = Instant::now();
    let p = prepared.program();
    if p.target
        .is_some_and(|t| t != proverb_target::Target::host())
    {
        return Err("core target assumptions do not match the LLVM backend; use C emission with a matching target toolchain".into());
    }
    let layouts = layouts(p)?;
    let mut ir = String::from(
        "target triple = \"x86_64-unknown-linux-gnu\"\n\
@stderr = external global ptr\n\
declare i32 @fputs(ptr, ptr)\n\
declare void @abort() noreturn\n\
declare void @llvm.assume(i1)\n\
declare ptr @malloc(i64)\n\
declare void @free(ptr)\n\
declare ptr @aligned_alloc(i64, i64)\n\
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n\
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)\n\
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)\n\
declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32)\n\
declare { i32, i1 } @llvm.usub.with.overflow.i32(i32, i32)\n\
declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32)\n",
    );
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
    // Only after whole-program verification, binding and ABI checks. The
    // executable and exported definitions are the only external roots.
    // Use the shared traversal for addresses, tables and drop glue too.
    let focused;
    let prepared = if native.optimize {
        let roots = p
            .functions
            .iter()
            .enumerate()
            .filter_map(|(id, f)| {
                (f.body.is_some() && matches!(f.linkage, Linkage::Export(_))).then_some(id)
            })
            .chain(entry)
            .collect::<Vec<_>>();
        focused = prepared.select_roots(&roots).map_err(|e| e.to_string())?;
        &focused
    } else {
        prepared
    };
    for (id, s) in p.statics.iter().enumerate() {
        if !prepared.emits_static(id) {
            continue;
        }
        let l = &layouts[s.ty.0];
        let mut bytes = vec![0u8; l.size as usize];
        // Where each operand goes and its type: the elements of an array,
        // the fields of a struct, or one constant.
        let parts: Vec<(usize, TypeId)> = match p.types[s.ty.0] {
            Type::Array(t, n) => (0..n as usize)
                .map(|i| (i * layouts[t.0].size as usize, t))
                .collect(),
            Type::Struct(sid) => p.structs[sid]
                .fields
                .iter()
                .zip(&l.fields)
                .map(|(f, off)| (*off as usize, f.ty))
                .collect(),
            _ => vec![(0, s.ty)],
        };
        // Function addresses (a member table) split the bytes into a
        // packed struct of byte runs and pointers.
        let mut addresses = vec![];
        for (v, &(at, ty)) in s.init.iter().zip(&parts) {
            let size = layouts[ty.0].size as usize;
            let bits = match v {
                Operand::U32(n) => u128::from(*n),
                Operand::Integer { value, .. } => value.bits(),
                Operand::Bool(b) => u128::from(*b),
                Operand::Char(n) => u128::from(*n),
                Operand::Unit => 0,
                // A witness in a member table.
                Operand::SizeOf(t) => u128::from(layouts[t.0].size),
                Operand::AlignOf(t) => u128::from(layouts[t.0].align),
                Operand::Function(f) => {
                    addresses.push((at, *f));
                    continue;
                }
                _ => return Err("unsupported LLVM static initializer".into()),
            };
            bytes[at..at + size].copy_from_slice(&bits.to_le_bytes()[..size]);
        }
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
        for (off, f) in addresses {
            if off > at {
                fields.push(run(&bytes[at..off]));
            }
            fields.push(("ptr".into(), format!("@pv_f{f}")));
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
        ir.push_str(&format!(
            "@pv_s{id} = internal constant <{{ {types} }}> <{{ {values} }}>, align {}\n",
            l.align
        ));
    }
    if p.uses_slot_stack() {
        // The slot stack (W5 of issues/witness-table-dictionaries.md).
        ir.push_str(&format!(
            "@pv_slot_base = internal global [{} x i8] zeroinitializer, align {}\n@pv_slot_top = internal global i64 0, align 8\n",
            proverb_erase::SLOT_STACK_BYTES,
            proverb_erase::SLOT_ALIGN
        ));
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
    #[cfg(target_arch = "x86_64")]
    let avx512 = native.optimize
        && (cpu == TargetCpu::V4
            || (cpu == TargetCpu::Native && std::is_x86_feature_detected!("avx512f")));
    #[cfg(not(target_arch = "x86_64"))]
    let avx512 = false;
    #[cfg(target_arch = "x86_64")]
    let avx2 = native.optimize
        && (cpu == TargetCpu::V3
            || (cpu == TargetCpu::Native && std::is_x86_feature_detected!("avx2")));
    #[cfg(not(target_arch = "x86_64"))]
    let avx2 = false;
    let windows = avx512 || avx2;
    if windows {
        ir.push_str("declare i32 @llvm.vector.reduce.add.v64i32(<64 x i32>)\n");
        ir.push_str("declare i64 @llvm.fshl.i64(i64, i64, i64)\n");
        ir.push_str("!8 = distinct !{!8, !9}\n!9 = !{!\"llvm.loop.unroll.count\", i32 8}\n");
        ir.push_str("!4 = distinct !{!4, !5}\n!5 = !{!\"llvm.loop.unroll.disable\"}\n");
    }
    let loops = if avx512 {
        ir.push_str("!0 = distinct !{!0, !1}\n!1 = !{!\"llvm.loop.vectorize.enable\", i1 false}\n");
        ir.push_str("declare <16 x i32> @llvm.x86.avx512.permvar.si.512(<16 x i32>, <16 x i32>)\n");
        ir.push_str(
            "declare <16 x i32> @llvm.vector.extract.v16i32.v64i32(<64 x i32>, i64 immarg)\n",
        );
        ir.push_str("declare i32 @llvm.vector.reduce.add.v16i32(<16 x i32>)\n");
        #[cfg(target_arch = "x86_64")]
        let bytes = cpu == TargetCpu::V4 || std::is_x86_feature_detected!("avx512bw");
        #[cfg(not(target_arch = "x86_64"))]
        let bytes = false;
        // x86-64-v4 does not require VNNI.
        #[cfg(target_arch = "x86_64")]
        let vnni = bytes && cpu == TargetCpu::Native && std::is_x86_feature_detected!("avx512vnni");
        #[cfg(not(target_arch = "x86_64"))]
        let vnni = false;
        if vnni {
            ir.push_str("declare <16 x i32> @llvm.x86.avx512.vpdpbusd.512(<16 x i32>, <16 x i32>, <16 x i32>)\n");
        }
        if bytes {
            ir.push_str(
                "declare <16 x i32> @llvm.x86.avx512.pmaddw.d.512(<32 x i16>, <32 x i16>)\n",
            );
            ir.push_str("declare <8 x i64> @llvm.x86.avx512.psad.bw.512(<64 x i8>, <64 x i8>)\ndeclare i64 @llvm.vector.reduce.add.v8i64(<8 x i64>)\n");
            ir.push_str("!6 = distinct !{!6, !7}\n!7 = !{!\"llvm.loop.unroll.count\", i32 4}\n");
        }
        #[cfg(target_arch = "x86_64")]
        let vbmi = bytes && cpu == TargetCpu::Native && std::is_x86_feature_detected!("avx512vbmi");
        #[cfg(not(target_arch = "x86_64"))]
        let vbmi = false;
        if vbmi {
            // Keep independent source and destination buffers on the
            // fall-through path. A layout preference, never an alias fact.
            ir.push_str("!10 = !{!\"branch_weights\", i32 1000, i32 1}\n");
            // LLVM 19 takes an explicit alignment. LLVM 23 upgrades
            // these declarations and calls when parsing the module.
            ir.push_str("declare <64 x i8> @llvm.masked.load.v64i8.p0(ptr, i32 immarg, <64 x i1>, <64 x i8>)\n");
            ir.push_str(
                "declare void @llvm.masked.store.v64i8.p0(<64 x i8>, ptr, i32 immarg, <64 x i1>)\n",
            );
            ir.push_str("declare <64 x i8> @llvm.x86.avx512.vpermi2var.qi.512(<64 x i8>, <64 x i8>, <64 x i8>)\n");
        }
        lower::LoopPolicy::Avx512 { bytes, vnni, vbmi }
    } else if avx2 {
        lower::LoopPolicy::Avx2
    } else if native.optimize && cpu == TargetCpu::X86_64 {
        ir.push_str("!2 = distinct !{!2, !3}\n!3 = !{!\"llvm.loop.unroll.count\", i32 16}\n");
        lower::LoopPolicy::UnrollFills
    } else {
        lower::LoopPolicy::Default
    };
    let ids = prepared.emitted_functions().collect::<Vec<_>>();
    let threads = prepared.options().threads;
    let packed = map_items(ids.len(), threads, |i| {
        let start = Instant::now();
        let id = ids[i];
        let policy = if windows || (native.optimize && prepared.table_candidate(id)) {
            Policy::Optimized
        } else if native.optimize {
            Policy::Scalar
        } else {
            Policy::Original
        };
        let planned = prepared.plan_body(id, policy);
        let analyzed = start.elapsed().as_secs_f64() * 1000.0;
        let start = Instant::now();
        let body = planned.pack()?;
        let packing = start.elapsed().as_secs_f64() * 1000.0;
        Ok((body, analyzed, packing))
    })
    .into_iter()
    .collect::<Result<Vec<_>>>()?;
    let recursion = if native.optimize {
        tuning::recursion(
            p,
            &layouts,
            ids.iter()
                .copied()
                .zip(packed.iter().map(|(body, ..)| (body.header(), body.code()))),
        )
    } else {
        tuning::Recursion::default()
    };
    let results = map_items(ids.len(), threads, |i| {
        let (body, analyzed, _) = &packed[i];
        let start = Instant::now();
        let strategy = tuning::select(loops, body.rewrite());
        let work = if windows || body.rewrite().is_some() {
            analyzed + start.elapsed().as_secs_f64() * 1000.0
        } else {
            0.0
        };
        (
            work,
            lower::function(
                prepared,
                &layouts,
                &type_ids,
                ids[i],
                &recursion,
                body,
                strategy,
                native.optimize && entry.is_some(),
            ),
        )
    });
    let mut analysis_ms = 0.0;
    for (work, result) in results {
        analysis_ms += work;
        ir.push_str(&result?);
    }
    if let Some(id) = entry {
        let ret = abi::scalar(p, p.functions[id].result);
        if let Some(ret) = ret {
            ir.push_str(&format!("define i32 @main() {{\n %r = call {ret} @pv_f{id}()\n %status = and i32 %r, 255\n ret i32 %status\n}}\n"));
        } else {
            ir.push_str(&format!(
                "define i32 @main() {{\n call void @pv_f{id}()\n ret i32 0\n}}\n"
            ));
        }
    }
    let lower_ms = start.elapsed().as_secs_f64() * 1000.0;
    let out = llvm::compile(&ir, native.optimize, native.retain_ir, cpu)?;
    Ok(Output {
        object: out.object,
        ir: out.ir,
        target: "x86_64-unknown-linux-gnu".into(),
        lower_ms,
        analysis_ms,
        packing_ms: packed.iter().map(|(_, _, ms)| ms).sum(),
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
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uniform_integer_repeats_fill_and_other_repeats_copy_disjoint_prefixes() {
        let ir = |count, element, value| {
            let mut types = vec![Type::U32, Type::Bool, Type::Unit];
            let element_id = if element == Type::U32 {
                TypeId(0)
            } else {
                types.push(element);
                TypeId(3)
            };
            let array_id = TypeId(types.len());
            types.push(Type::Array(element_id, count));
            let p = Program {
                types,
                functions: vec![Function {
                    name: "repeat".into(),
                    linkage: Linkage::C,
                    params: vec![],
                    result: TypeId(0),
                    locals: vec![Local {
                        name: "array".into(),
                        ty: array_id,
                    }],
                    body: Some(StmtId(2)),
                    statements: vec![
                        Stmt::Assign(Place::local(LocalId(0)), Value::ArrayRepeat(value)),
                        Stmt::Return(Operand::U32(0)),
                        Stmt::Block(vec![StmtId(0), StmtId(1)]),
                    ],
                }],
                ..Program::default()
            };
            emit(
                &p,
                &Options::default(),
                &NativeOptions {
                    optimize: false,
                    retain_ir: true,
                },
            )
            .unwrap()
            .ir
            .unwrap()
        };
        for count in [1, 2, 1024, 100_001] {
            let zero = ir(count, Type::U32, Operand::U32(0));
            assert_eq!(zero.matches("call void @llvm.memset").count(), 1);
            assert!(zero.contains(&format!("i8 0, i64 {}, i1 false", count * 4)));
            // One final copy to the local is allowed, no expanding copies.
            assert!(zero.matches("call void @llvm.memmove").count() <= 1);
        }
        let signed = ir(
            7,
            Type::Integer {
                bits: 16,
                signed: true,
            },
            Operand::Integer {
                bits: 16,
                signed: true,
                value: IntegerValue::Signed(0),
            },
        );
        assert!(signed.contains("i8 0, i64 14, i1 false"));
        let ones = ir(1024, Type::U32, Operand::U32(u32::MAX));
        assert!(ones.contains("i8 -1, i64 4096, i1 false"));
        let repeated = ir(3, Type::U32, Operand::U32(0x27272727));
        assert!(repeated.contains("i8 39, i64 12, i1 false"));
        let other = ir(1024, Type::U32, Operand::U32(0x01020304));
        assert!(!other.contains("call void @llvm.memset"));
        assert_eq!(other.matches("call void @llvm.memcpy").count(), 10);
        assert_eq!(other.matches("call void @llvm.memmove").count(), 1);
    }
}
