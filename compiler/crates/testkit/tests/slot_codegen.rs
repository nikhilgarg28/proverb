//! Inspect the verified IR and both native emitters for the same source.
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_erase::*;
use proverb_target::Target;
use proverb_testkit::{checked, test_options};

fn kernel(source: &str, optimize: bool) -> Program {
    let target = Target::host();
    checked::with_program(source, target, |checked, main| {
        let roots = checked.roots([main.as_str()]).unwrap();
        let policy = if optimize {
            Specialization::AlwaysSpecialize
        } else {
            Specialization::AlwaysShare
        };
        let mut ir = Erasure::new(&checked, target, policy)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        ir.functions
            .iter_mut()
            .find(|f| f.name == main)
            .unwrap()
            .linkage = Linkage::Export("probe".into());
        ir
    })
    .unwrap()
}

const EMPTY: &str = "
use std::heap::Slot;
fn main() -> u32 {
    let a: [Slot<u32>; 100] = [Slot::Uninit; 100];
    42
}";

const WRITE: &str = "
use std::heap::Slot;
fn set(s: &mut Slot<u32>) -> u32 {
    s = Slot::Init(37);
    match s { Slot::Init(x) => x, Slot::Uninit => unreachable(_) }
}
fn main() -> u32 {
    let mut a: [Slot<u32>; 100] = [Slot::Uninit; 100];
    set(&mut a[73])
}";

const REPEAT: &str = "
#[derive(Copy)]
union Cell { Empty, Full(u32) }
fn main() -> u32 {
    let a: [Cell; 100] = [Cell::Empty; 100];
    42
}";

fn native(ir: &Program, optimize: bool) -> (String, String) {
    let options = test_options();
    let llvm = proverb_backend_llvm::emit(
        ir,
        &options,
        &proverb_backend_llvm::NativeOptions {
            optimize,
            retain_ir: true,
            ..Default::default()
        },
    )
    .unwrap()
    .ir
    .unwrap();
    let clif = proverb_backend_cranelift::emit(
        ir,
        &options,
        &proverb_backend_cranelift::NativeOptions {
            optimize,
            retain_ir: true,
        },
    )
    .unwrap()
    .ir
    .unwrap();
    (llvm, clif)
}

fn writes(text: &str) -> usize {
    text.lines()
        .filter(|l| l.trim_start().starts_with("store"))
        .count()
}

#[test]
fn slot_stores() {
    for optimize in [false, true] {
        for source in [EMPTY, REPEAT, WRITE] {
            let ir = kernel(source, optimize);
            let mut constructors = 0;
            let mut payloads = 0;
            for f in ir.functions.iter() {
                let plan = proverb_codegen::slots::Plan::new(&ir, f);
                for (i, before) in f.statements.iter().enumerate() {
                    if matches!(before, Stmt::Assign(_, Value::Enum(_, _, os)) if os.is_empty()) {
                        constructors += 1;
                    }
                    let after = plan.statement(f, StmtId(i));
                    match after {
                        Stmt::Assign(
                            _,
                            Value::Enum(..) | Value::Array(_) | Value::ArrayRepeat(_),
                        )
                        | Stmt::CopyBytes(..)
                        | Stmt::SetBytes(..)
                        | Stmt::MoveBytes(..) => {
                            panic!("unexpected initialization or copy: {after:?}")
                        }
                        Stmt::Assign(dst, Value::Use(Operand::U32(37))) => {
                            assert!(matches!(
                                dst.path.last(),
                                Some(Proj::Payload { field: 0, .. })
                            ));
                            payloads += 1;
                        }
                        _ => {}
                    }
                }
            }
            assert!(constructors > 0);
            assert_eq!(payloads, usize::from(source == WRITE));
            let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
            assert!(!c.contains("pv_elem = "));
            let (llvm, clif) = native(&ir, optimize);
            assert!(llvm.contains("@probe") && clif.contains("function"));
            for text in [&llvm, &clif] {
                for line in text.lines().filter(|l| !l.starts_with("declare")) {
                    assert!(
                        !["memset", "memcpy", "memmove"]
                            .iter()
                            .any(|s| line.contains(s)),
                        "{line}"
                    );
                }
                if source != WRITE {
                    assert_eq!(writes(text), 0, "{text}");
                }
            }
        }
    }
}

#[test]
fn a_tag_is_stored_even_when_its_payload_is_empty() {
    // Keep the enum's shape and vary only whether it has a runtime tag.
    let ir = kernel(&REPEAT.replace("union Cell", "enum Cell"), false);
    let f = ir
        .functions
        .iter()
        .find(|f| f.name.ends_with("main"))
        .unwrap();
    let plan = proverb_codegen::slots::Plan::new(&ir, f);
    assert!((0..f.statements.len()).any(|i| matches!(
        plan.statement(f, StmtId(i)),
        Stmt::Assign(_, Value::ArrayRepeat(_))
    )));
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    assert!(c.contains("pv_elem = "));
    // At O3 a dead local can disappear after lowering, including its tag.
    let (llvm, clif) = native(&ir, false);
    assert!(writes(&llvm) > 0 && writes(&clif) > 0);
}

#[test]
fn replace_preserves_a_live_old_payload() {
    let source = include_str!("source-runs/union-match-proof.prvb");
    for optimize in [false, true] {
        let ir = kernel(source, optimize);
        let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
        let harness = "\nint main(void) { return probe() != 7; }\n";
        assert_eq!(
            proverb_testkit::run_c(&(c + harness), optimize, true).unwrap(),
            ""
        );
    }
}

#[test]
fn a_filled_slot_moves_as_its_payload() {
    let source = r#"
use foundation::mem::{reinterpret, reinterprets};
use foundation::logical::{subst, sym};
use std::partial::{Slot, slot_image};

fn main(x: u32) -> u32 {
    let v = snap!(x);
    let s = Slot::Init(x);
    let _images = slot_image<u32>();
    let filled: @(forall |y: Snap<u32>| reinterprets<Slot<u32>, u32>(Slot::Init(y), y)) = _;
    let eq: @(snap!(s) === Slot::Init(v)) = _;
    let _image = subst(sym(eq), |q: Snap<Slot<u32>>| reinterprets<Slot<u32>, u32>(q, v), filled(v));
    reinterpret(s, v)
}
"#;
    for optimize in [false, true] {
        let ir = kernel(source, optimize);
        assert!(!ir.functions.iter().any(|f| f.name.contains("slot_image")));
        if optimize {
            // The optimized LLVM entry returns its argument directly.
            let (llvm, _) = native(&ir, true);
            let (_, rest) = llvm.split_once("@probe(").expect("exported conversion");
            let (body, _) = rest.split_once('}').unwrap();
            let instructions: Vec<_> = body
                .lines()
                .skip(1)
                .map(str::trim)
                .filter(|s| !s.is_empty() && !s.ends_with(':'))
                .collect();
            assert_eq!(instructions, ["ret i32 %a0"], "{llvm}");
        }
    }
}

#[test]
fn struct_conversions_erase_to_the_argument() {
    let source = r#"
use std::partial::{Partible, finish, open};

#[derive(Partible)]
struct Inner<T> { value: T }
#[derive(Partible)]
struct Outer { inner: Inner<u32> }

fn main(x: u32) -> u32 {
    let p = open(Outer { inner: Inner { value: x } });
    let v: Outer = finish<Outer>(p);
    v.inner.value
}
"#;
    let ir = kernel(source, true);
    let (llvm, _) = native(&ir, true);
    let (_, rest) = llvm.split_once("@probe(").expect("exported conversion");
    let (body, _) = rest.split_once('}').unwrap();
    let instructions: Vec<_> = body
        .lines()
        .skip(1)
        .map(str::trim)
        .filter(|s| !s.is_empty() && !s.ends_with(':'))
        .collect();
    assert_eq!(instructions, ["ret i32 %a0"], "{llvm}");
}
