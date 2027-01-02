//! The instruction that each atomic step becomes, by its order, on every
//! backend and on three CPUs (`mach.atomic`, `mach.thread`): the one its
//! order needs, and after a step that reads and is no acquire the branch
//! that keeps later stores behind it.

use proverb_erase::*;
use std::fmt::Write;

#[path = "common/clang.rs"]
mod clang;

const ORDERS: [Order; 5] = [
    Order::Relaxed,
    Order::Acquire,
    Order::Release,
    Order::AcqRel,
    Order::SeqCst,
];

/// A step on a `u32` with its order, and for an exchange the order of the
/// case where it only loads.
type Step = (AtomicOp, Order, Order);

fn acquires(order: Order) -> bool {
    matches!(order, Order::Acquire | Order::AcqRel | Order::SeqCst)
}

fn releases(order: Order) -> bool {
    matches!(order, Order::Release | Order::AcqRel | Order::SeqCst)
}

fn steps() -> Vec<Step> {
    use AtomicOp as A;
    use Order as O;
    let mut steps = vec![];
    for order in ORDERS {
        if !matches!(order, O::Release | O::AcqRel) {
            steps.push((A::Load, order, order));
        }
        if !matches!(order, O::Acquire | O::AcqRel) {
            steps.push((A::Store, order, order));
        }
        if order != O::Relaxed {
            steps.push((A::Fence, order, order));
        }
        for op in [
            A::Swap,
            A::Add,
            A::Sub,
            A::And,
            A::Or,
            A::Xor,
            A::Min,
            A::Max,
        ] {
            steps.push((op, order, order));
        }
        for failed in [O::Relaxed, O::Acquire, O::SeqCst] {
            steps.push((A::CompareExchange, order, failed));
        }
    }
    steps
}

/// One exported function for the step on a static, which returns what the step
/// found.
fn function(step: Step, name: &str) -> Function {
    let (op, order, failed) = step;
    let (number, boolean) = (TypeId(0), TypeId(1));
    let place = |i| Place::local(LocalId(i));
    let read = |i| Operand::Read(place(i));
    let at = Place::static_(0).field(0);
    let (step, result) = match op {
        AtomicOp::Fence => (Stmt::Fence(order), read(0)),
        AtomicOp::CompareExchange => (
            Stmt::CompareExchange {
                order,
                failed,
                done: place(3),
                old: place(2),
                at,
                expected: read(0),
                new: read(1),
            },
            read(2),
        ),
        _ => (
            Stmt::Atomic {
                op,
                order,
                old: (op != AtomicOp::Store).then(|| place(2)),
                at,
                value: (op != AtomicOp::Load).then(|| read(0)),
            },
            read(if op == AtomicOp::Store { 0 } else { 2 }),
        ),
    };
    Function {
        name: name.into(),
        linkage: Linkage::Export(name.into()),
        params: (0..2)
            .map(|i| Param {
                local: LocalId(i),
                mode: Mode::Value,
                limits: None,
                apart: true,
            })
            .collect(),
        result: number,
        locals: [
            ("a", number),
            ("b", number),
            ("old", number),
            ("done", boolean),
        ]
        .into_iter()
        .map(|(name, ty)| Local {
            name: name.into(),
            ty,
        })
        .collect(),
        body: Some(StmtId(2)),
        statements: vec![
            step,
            Stmt::Return(result),
            Stmt::Block(vec![StmtId(0), StmtId(1)]),
        ],
    }
}

fn name(i: usize) -> String {
    format!("step_{i}")
}

/// All the steps in one program, so that no backend may take the static for
/// one that never changes or is never read.
fn program(steps: &[Step]) -> Program {
    let functions = steps.iter().enumerate();
    Program {
        types: vec![Type::U32, Type::Bool, Type::Unit, Type::Struct(0)],
        structs: vec![Struct {
            name: "Shared".into(),
            foreign: false,
            linkage: Linkage::Internal,
            copy: false,
            discard: true,
            has_erased_fields: false,
            align: None,
            shared_writes: true,
            fixed: false,
            numbers: vec![],
            fields: vec![Field {
                name: "value".into(),
                ty: TypeId(0),
            }],
        }],
        statics: vec![Static {
            name: "shared".into(),
            ty: TypeId(3),
            init: vec![Operand::U32(0)],
            variants: vec![],
        }]
        .into(),
        functions: functions
            .map(|(i, step)| function(*step, &name(i)))
            .collect::<Vec<_>>()
            .into(),
        ..Program::default()
    }
}

/// The code of each step from the C backend through clang.
fn through_c(triple: &str, flags: &[&str], steps: &[Step]) -> Vec<String> {
    let c = proverb_backend_c::emit(&program(steps), &Default::default()).unwrap();
    let mut all = vec!["-O2", "-S", "-fno-pic"];
    all.extend(flags);
    let code = clang::compile(triple, &all, &c).unwrap_or_else(|e| panic!("{triple}: {e}"));
    let of = |i: usize| {
        let after = code.split_once(&format!("\n{}:", name(i))).unwrap().1;
        after.split_once(".Lfunc_end").unwrap().0.to_owned()
    };
    (0..steps.len()).map(of).collect()
}

/// The C name of a symbol: macOS writes `_name` for `name`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn symbol(name: &str) -> &str {
    match cfg!(target_os = "macos") {
        true => name.strip_prefix('_').unwrap_or(name),
        false => name,
    }
}

/// The function that a line of `objdump -dr` calls: in a relocation, or already
/// in the instruction.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn callee(line: &str) -> Option<&str> {
    let calls = ["R_X86_64_PLT32", "R_AARCH64_CALL26", "ARM64_RELOC_BRANCH26"];
    if let Some((_, name)) = calls.iter().find_map(|r| line.split_once(r)) {
        let name = name.trim();
        return Some(symbol(name.strip_suffix("-0x4").unwrap_or(name)));
    }
    let words: Vec<_> = line.split_whitespace().collect();
    let name = words.last()?.strip_prefix('<')?.strip_suffix('>')?;
    (words.iter().any(|w| matches!(*w, "call" | "bl"))).then_some(symbol(name))
}

/// The code of each step in the object file: its exported function and the
/// functions that this one calls.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn disassembled(steps: &[Step], object: &[u8]) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("steps.o");
    std::fs::write(&path, object).unwrap();
    let out = std::process::Command::new("objdump")
        .args(["-dr", "--no-show-raw-insn"])
        .arg(path)
        .output()
        .expect("objdump reads object files");
    assert!(out.status.success());
    let text = String::from_utf8(out.stdout).unwrap();
    // LLVM gives the start of a section on macOS a name, which hides the one of
    // the first function.
    let first = match text.contains("<_step_0>:") {
        true => "<_pv_f0>",
        false => "<_step_0>",
    };
    let text = text.replace("<ltmp0>", first);
    // `0000000000000000 <name>:` and its lines, up to an empty one
    let functions: std::collections::BTreeMap<_, _> = (text.split("\n\n"))
        .filter_map(|f| f.split_once(" <")?.1.split_once(">:\n"))
        .map(|(name, code)| (symbol(name), code))
        .collect();
    let of = |i: usize| {
        let code = functions[name(i).as_str()];
        let called = (code.lines())
            .filter_map(callee)
            .filter_map(|callee| functions.get(callee).copied());
        std::iter::once(code).chain(called).collect()
    };
    (0..steps.len()).map(of).collect()
}

/// Check every step's code with `wrong`, which says what is missing in it.
fn check(
    cpu: &str,
    steps: &[Step],
    codes: &[String],
    wrong: impl Fn(Step, &str) -> Option<String>,
) {
    let mut errors = String::new();
    for (step, code) in steps.iter().zip(codes) {
        // one space between the parts of a line, whatever the tool writes
        let code: Vec<_> = (code.lines())
            .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect();
        let code = code.join("\n");
        if let Some(e) = wrong(*step, &code) {
            writeln!(errors, "{cpu}: {step:?}: {e} in\n{code}").unwrap();
        }
    }
    assert!(errors.is_empty(), "{errors}");
}

/// Whether every part is in the code, in this order.
fn has(code: &str, parts: &[&str]) -> bool {
    let mut rest = code;
    parts.iter().all(|part| match rest.split_once(part) {
        Some((_, after)) => {
            rest = after;
            true
        }
        None => false,
    })
}

fn missing(code: &str, any: &[&[&str]]) -> Option<String> {
    (!any.iter().any(|parts| has(code, parts))).then(|| format!("none of {any:?}"))
}

/// On x86-64 a plain move loads with every order and stores with every order
/// but `SeqCst`; whatever reads and writes in one is locked.
fn x86(step: Step, code: &str) -> Option<String> {
    use AtomicOp as A;
    let locked: &[&[&str]] = &[&["xchg"], &["mfence"], &["lock"]];
    match step {
        (A::Load, ..) => missing(code, &[&["mov"]]),
        (A::Store, Order::SeqCst, _) => missing(code, locked),
        (A::Store, ..) => missing(code, &[&["mov"]]),
        (A::Fence, Order::SeqCst, _) => missing(code, &[&["mfence"], &["lock"]]),
        (A::Fence, ..) => None,
        (A::Swap, ..) => missing(code, &[&["xchg"]]),
        (A::Add | A::Sub, ..) => missing(code, &[&["lock xadd"], &["lock cmpxchg"]]),
        _ => missing(code, &[&["lock cmpxchg"]]),
    }
}

#[test]
fn x86_locks_what_reads_and_writes_in_one() {
    let steps = steps();
    let c = through_c("x86_64-unknown-linux-gnu", &[], &steps);
    check("C on x86-64", &steps, &c, x86);
    // no order but `SeqCst` costs a store or a fence anything
    for (step, code) in steps.iter().zip(&c) {
        if matches!(step.0, AtomicOp::Load | AtomicOp::Store | AtomicOp::Fence)
            && step.1 != Order::SeqCst
        {
            assert!(
                !["xchg", "mfence", "lock"].iter().any(|i| code.contains(i)),
                "{step:?}: {code}"
            );
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn the_native_backends_lock_the_same_steps() {
    let steps = steps();
    let p = program(&steps);
    for optimize in [false, true] {
        let native = proverb_backend_cranelift::NativeOptions {
            optimize,
            ..Default::default()
        };
        let out = proverb_backend_cranelift::emit(&p, &Default::default(), &native).unwrap();
        check("Cranelift", &steps, &disassembled(&steps, &out.object), x86);
        let native = proverb_backend_llvm::NativeOptions {
            optimize,
            ..Default::default()
        };
        let out = proverb_backend_llvm::emit(&p, &Default::default(), &native).unwrap();
        check("LLVM", &steps, &disassembled(&steps, &out.object), x86);
    }
}

/// What keeps later stores behind a step doesn't ask for the value it found.
/// So a count whose old value isn't wanted, or is only tested, goes up and
/// down without a register for it.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn a_count_needs_no_register_for_what_it_was() {
    let steps = [
        (AtomicOp::Add, Order::Relaxed, Order::Relaxed),
        (AtomicOp::Sub, Order::Release, Order::Release),
    ];
    let mut p = program(&steps);
    let mut functions: Vec<_> = p.functions.iter().cloned().collect();
    for f in &mut functions {
        f.statements[1] = Stmt::Return(Operand::Read(Place::local(LocalId(1))));
    }
    p.functions = functions.into();
    let plain = |_: Step, code: &str| {
        let in_place = missing(code, &[&["lock add"], &["lock sub"]]);
        in_place.or_else(|| code.contains("xadd").then(|| "reads the old value".into()))
    };
    let native = proverb_backend_llvm::NativeOptions {
        optimize: true,
        ..Default::default()
    };
    let out = proverb_backend_llvm::emit(&p, &Default::default(), &native).unwrap();
    check("LLVM", &steps, &disassembled(&steps, &out.object), plain);
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    let flags = ["-O2", "-S", "-fno-pic"];
    let code = clang::compile("x86_64-unknown-linux-gnu", &flags, &c).unwrap();
    assert!(!code.contains("xadd"), "{code}");
}

/// The step with an order that covers the one of the case where it only
/// loads: some C compilers refuse an exchange whose failure is the stronger,
/// so the C backend raises the whole step to it.
fn covering((op, order, failed): Step) -> Step {
    let order = match (order, failed) {
        (_, Order::SeqCst) => Order::SeqCst,
        (Order::Relaxed, Order::Acquire) => Order::Acquire,
        (Order::Release, Order::Acquire) => Order::AcqRel,
        _ => order,
    };
    (op, order, failed)
}

/// A step that reads and is no acquire, for its own order or for the case
/// where it only loads.
fn reads_first((op, order, failed): Step) -> bool {
    !matches!(op, AtomicOp::Store | AtomicOp::Fence) && !(acquires(order) && acquires(failed))
}

/// ARM's forms of a step without the single instructions of Armv8.1. `mark`
/// stands before the branch that keeps later stores behind the step. It is on
/// all 64 bits, so `cbnz x`: `cbnz w` tests whether a store went through.
fn arm_pairs(step: Step, code: &str, mark: &[&str]) -> Option<String> {
    use AtomicOp as A;
    let (op, order, failed) = covering(step);
    let load = if acquires(order) || (op == A::CompareExchange && acquires(failed)) {
        "ldaxr"
    } else {
        "ldxr"
    };
    let store = if releases(order) { "stlxr" } else { "stxr" };
    let step_code = match op {
        // `ldapr`, where the CPU has it, is an acquire and no more
        A::Load if order == Order::Acquire => missing(code, &[&["ldar w"], &["ldapr w"]]),
        A::Load if acquires(order) => missing(code, &[&["ldar w"]]),
        A::Load => missing(code, &[&["ldr w"]]),
        A::Store if releases(order) => missing(code, &[&["stlr w"]]),
        A::Store => missing(code, &[&["str w"]]),
        A::Fence if order == Order::Acquire => missing(code, &[&["dmb ishld"]]),
        A::Fence => missing(code, &[&["dmb ish\n"]]),
        _ => missing(code, &[&[load, store]]),
    };
    step_code.or_else(|| arm_branches(step, code, mark))
}

fn arm_branches(step: Step, code: &str, mark: &[&str]) -> Option<String> {
    let branch = [mark, &["cbnz x"]].concat();
    reads_first(covering(step)).then(|| missing(code, &[&branch]))?
}

/// The same with those instructions. `least` and `most` are what the backend
/// makes the smaller and the larger of two numbers with.
fn arm_single(step: Step, code: &str, mark: &[&str], [least, most]: [&str; 2]) -> Option<String> {
    use AtomicOp as A;
    let (op, order, failed) = covering(step);
    let takes = acquires(order) || (op == A::CompareExchange && acquires(failed));
    let form = match (takes, releases(order)) {
        (false, false) => "",
        (true, false) => "a",
        (false, true) => "l",
        (true, true) => "al",
    };
    let name = match op {
        A::Load | A::Store | A::Fence => return arm_pairs(step, code, mark),
        A::Swap => "swp",
        A::CompareExchange => "cas",
        A::Min => least,
        A::Max => most,
        A::Add | A::Sub => "ldadd",
        A::And => "ldclr",
        A::Or => "ldset",
        A::Xor => "ldeor",
    };
    missing(code, &[&[&format!("{name}{form} w")]]).or_else(|| arm_branches(step, code, mark))
}

#[test]
fn arm_has_the_form_of_each_order() {
    let steps = steps();
    let triple = "aarch64-unknown-linux-gnu";
    let codes = through_c(triple, &["-march=armv8-a", "-mno-outline-atomics"], &steps);
    check("Armv8", &steps, &codes, |step, code| {
        arm_pairs(step, code, &["APP"])
    });
    let codes = through_c(triple, &["-march=armv8.1-a"], &steps);
    // the C backend makes the smaller and the larger of exchanges
    check("Armv8.1", &steps, &codes, |step, code| {
        arm_single(step, code, &["APP"], ["cas", "cas"])
    });
}

/// Every step of Cranelift's is the one for `SeqCst`, which reads with an
/// acquire, so it needs no branch.
#[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
#[test]
fn the_native_backends_have_the_same_forms_on_arm() {
    let steps = steps();
    let p = program(&steps);
    let minmax = ["ldumin", "ldumax"];
    let strongest = |(op, ..): Step| (op, Order::SeqCst, Order::SeqCst);
    for optimize in [false, true] {
        let native = proverb_backend_cranelift::NativeOptions {
            optimize,
            ..Default::default()
        };
        let out = proverb_backend_cranelift::emit(&p, &Default::default(), &native).unwrap();
        let codes = disassembled(&steps, &out.object);
        check("Cranelift", &steps, &codes, |step, code| {
            let step = strongest(step);
            let single = arm_single(step, code, &[], minmax)?;
            Some(format!("{single} and {}", arm_pairs(step, code, &[])?))
        });
        for cpu in [
            proverb_backend_llvm::TargetCpu::default(),
            proverb_backend_llvm::TargetCpu::Native,
        ] {
            let native = proverb_backend_llvm::NativeOptions {
                optimize,
                cpu,
                ..Default::default()
            };
            let out = proverb_backend_llvm::emit(&p, &Default::default(), &native).unwrap();
            let codes = disassembled(&steps, &out.object);
            // every ARM processor of Apple's for macOS has these
            let single = cfg!(target_os = "macos") || codes.iter().any(|c| c.contains("ldadd"));
            check("LLVM", &steps, &codes, |step, code| match single {
                true => arm_single(step, code, &[], minmax),
                false => {
                    let error = arm_pairs(step, code, &[])?;
                    // unoptimized, each is the loop for `SeqCst`
                    let strong = arm_pairs(strongest(step), code, &[])
                        .or_else(|| arm_branches(step, code, &[]));
                    (optimize || strong.is_some()).then_some(error)
                }
            });
        }
    }
}

#[test]
#[cfg_attr(
    target_os = "macos",
    ignore = "Apple's clang does not build for this processor"
)]
fn risc_v_has_the_form_of_each_order() {
    use AtomicOp as A;
    let form = |step: Step, code: &str| {
        let (op, order, failed) = covering(step);
        let bits = match (acquires(order), releases(order)) {
            (false, false) => " ",
            (true, false) => ".aq ",
            (false, true) => ".rl ",
            (true, true) => ".aqrl ",
        };
        let one = |name: &str| missing(code, &[&[&format!("{name}.w{bits}")]]);
        let step_code = match op {
            A::Load if order == Order::SeqCst => {
                missing(code, &[&["fence rw, rw", "lw ", "fence r, rw"]])
            }
            A::Load if acquires(order) => missing(code, &[&["lw ", "fence r, rw"]]),
            A::Load => missing(code, &[&["lw "]]),
            A::Store if releases(order) => missing(code, &[&["fence rw, w", "sw "]]),
            A::Store => missing(code, &[&["sw "]]),
            A::Fence => missing(
                code,
                match order {
                    Order::Acquire => &[&["fence r, rw"]],
                    Order::Release => &[&["fence rw, w"]],
                    Order::AcqRel => &[&["fence.tso"], &["fence rw, rw"]],
                    _ => &[&["fence rw, rw"]],
                },
            ),
            A::Swap => one("amoswap"),
            A::Add | A::Sub => one("amoadd"),
            A::And => one("amoand"),
            A::Or => one("amoor"),
            A::Xor => one("amoxor"),
            // the C backend makes these of exchanges
            A::Min | A::Max | A::CompareExchange => {
                let takes = acquires(order) || (op == A::CompareExchange && acquires(failed));
                let load = if takes { "lr.w.aq" } else { "lr.w" };
                missing(
                    code,
                    if releases(order) {
                        &[&["lr.w", "sc.w.rl"]]
                    } else {
                        &[&["lr.w", "sc.w"]]
                    },
                )
                .or_else(|| missing(code, &[&[load]]))
            }
        };
        step_code
            .or_else(|| reads_first(covering(step)).then(|| missing(code, &[&["APP", "bnez"]]))?)
    };
    let steps = steps();
    let codes = through_c("riscv64-unknown-linux-gnu", &["-march=rv64gc"], &steps);
    check("RISC-V", &steps, &codes, form);
}

/// A CPU for which no branch is known to keep a later store behind a load
/// reads with an acquire instead.
#[test]
#[cfg_attr(
    target_os = "macos",
    ignore = "Apple's clang does not build for this processor"
)]
fn another_cpu_reads_with_an_acquire() {
    let steps = steps();
    let codes = through_c("powerpc64le-unknown-linux-gnu", &[], &steps);
    let is_load = |step: Step| step == (AtomicOp::Load, Order::Relaxed, Order::Relaxed);
    check("POWER", &steps, &codes, |step, code| {
        is_load(step).then(|| missing(code, &[&["lwz ", "isync"], &["lwz ", "lwsync"]]))?
    });
}
