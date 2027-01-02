//! What the compiler's evaluator gives for functions of source programs,
//! with std's own code in them. `cargo xtask diff-run` compares it with the
//! Lean model on Core programs.

#[path = "../src/checked.rs"]
#[allow(dead_code)]
mod checked;

use proverb_erase::chapter13::{Specialization, erase_with};
use proverb_eval::{Bound, Budget, NoHost, Prepared, Stop, Val};
use proverb_target::Target;

/// The result of the function `name` of the program `source`.
fn result(source: &str, name: &str) -> Result<Val, Stop> {
    let target = Target::host();
    checked::with_program(source, target, |program, main| {
        let ir = erase_with(&program, target, Specialization::AlwaysSpecialize, 1).unwrap();
        let path = format!("{}{name}", main.strip_suffix("main").unwrap());
        let entry = (ir.functions.iter().position(|f| f.name == path)).expect("the function");
        let prepared = Prepared::new(&ir, entry, |_| false)?;
        prepared.evaluate(vec![], Budget::default(), &mut NoHost).0
    })
    .unwrap()
}

/// The numbers and booleans in a value, in order.
fn scalars(v: &Val, out: &mut Vec<u128>) {
    match v {
        Val::Int(n) => out.push(*n),
        Val::Bool(b) => out.push(u128::from(*b)),
        Val::Struct(vs) | Val::Array(vs) | Val::Enum(_, vs) => {
            vs.iter().for_each(|v| scalars(v, out));
        }
        _ => {}
    }
}

fn numbers(source: &str, name: &str) -> Vec<u128> {
    let mut out = vec![];
    scalars(&result(source, name).unwrap(), &mut out);
    out
}

#[test]
fn an_atomic_is_the_value_it_starts_with() {
    let source = "use std::sync::Atomic;
struct Stats { hits: Atomic<u64>, full: Atomic<bool> }
fn stats() -> Stats { Stats { hits: Atomic::new(7), full: Atomic::new(true) } }
fn main() -> u32 { let _s = stats(); 42 }";
    assert_eq!(numbers(source, "stats"), [7, 1]);
}

#[test]
fn a_loop_fills_a_table() {
    let source = "fn table() -> [u32; 256] {
    let mut t = [0u32; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut c: u32 = (i % 256) as u32;
        let mut k = 0u32;
        while k < 8 {
            c = if c & 1 == 1 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
            k += 1;
        }
        t[i] = c;
        i += 1;
    }
    t
}
fn main() -> u32 { let t = table(); t[1] % 43 }";
    // The table of CRC-32, as it is published.
    let table = numbers(source, "table");
    assert_eq!(table.len(), 256);
    assert_eq!(table[..3], [0, 0x7707_3096, 0xEE0E_612C]);
    assert_eq!(table[255], 0x2D02_EF8D);
}

#[test]
fn a_loop_without_end_and_a_function_without_a_body_are_refused() {
    let source = "fn endless() -> u32 {
    let mut i = 0u32;
    while i != 5 { i = i.wrapping_add(2); }
    i
}
fn turned() -> u32 { 0x1234_5678u32.rotate_left(8) }
fn main() -> u32 {
    if 1u32 == 2 { let _ = endless(); }
    let _ = turned();
    42
}";
    assert_eq!(result(source, "endless"), Err(Stop::Over(Bound::Steps)));
    let Err(Stop::Stuck(why)) = result(source, "turned") else {
        panic!("a function with no body ran");
    };
    assert!(why.contains("rotate_left"), "{why}");
}

#[test]
fn wide_unsigned_shift() {
    assert_eq!(
        numbers(
            "fn sh(a: i32, n: u128) -> i32 { a >> n }
fn shifted() -> i32 { sh(-5, 1u128 << 127) }
fn main() -> u32 { let _ = shifted(); 0 }",
            "shifted"
        ),
        [u128::MAX]
    );
}

#[test]
fn a_static_is_made_by_the_real_atomic_constructor() {
    use proverb_core::chapter13::Datum;
    checked::with_program(
        "use std::sync::Atomic;
static N: Atomic<u32> = Atomic::new(0);
fn main() {}",
        Target::host(),
        |checked, _| {
            let n = checked
                .program()
                .statics
                .iter()
                .find(|s| s.name.ends_with("::N"))
                .unwrap();
            assert!(n.shared && matches!(n.init, Datum::Run { .. }));
            let ir = erase_with(
                &checked,
                Target::host(),
                Specialization::AlwaysSpecialize,
                1,
            )
            .unwrap();
            let data = ir.statics.iter().find(|s| s.name == n.name).unwrap();
            assert_eq!(data.init, [proverb_erase::Operand::U32(0)]);
        },
    )
    .unwrap();
}

#[test]
fn a_made_static_can_borrow_abort() {
    let source = "use std::sync::Atomic;
const fn counter() -> Atomic<u32> needs(&Abort) { Atomic::new(42) }
static N: Atomic<u32> = counter();
fn main() {}";
    checked::with_program(source, Target::host(), |checked, _| {
        let p = checked.program();
        for lang in ["root.abort", "root.globals"] {
            assert!(
                p.structs.iter().any(|s| s.root.as_deref() == Some(lang)),
                "missing {lang}"
            );
        }
        let ir = erase_with(
            &checked,
            Target::host(),
            Specialization::AlwaysSpecialize,
            1,
        )
        .unwrap();
        let n = ir.statics.iter().find(|s| s.name.ends_with("::N")).unwrap();
        assert_eq!(n.init, [proverb_erase::Operand::U32(42)]);
    })
    .unwrap();
}

#[test]
fn the_core_rejects_a_made_result_reaching_globals() {
    use proverb_core::chapter13 as c;
    let source = "use std::sync::Atomic;
struct Hidden { count: Atomic<u32>, key: Option<Globals> }
const fn hidden() -> Hidden { Hidden { count: Atomic::new(7), key: None } }
fn main() {}";
    let (mut store, mut p) = checked::elaborated(source, Target::host()).unwrap();
    let (g, sig) = p.fns.iter().find(|(g, _)| g.ends_with("::hidden")).unwrap();
    let c::FnResult::Owned { ty } = &sig.ret else {
        panic!()
    };
    // Go past source admission to exercise the independent core check.
    p.statics.push(c::StaticDecl {
        name: "H".into(),
        ty: ty.clone(),
        mutable: false,
        shared: true,
        thread: false,
        init: c::Datum::Run {
            f: g.clone(),
            x: Box::new(c::Datum::Absent),
        },
    });
    let lib = proverb_sysroot::ensure(Target::host(), &mut |_| {}).unwrap();
    let error = c::check::check_and_fill(
        &mut store,
        &mut p,
        &proverb_elab::from_typed::FactSearch,
        lib.kernel.as_deref(),
        1,
    )
    .unwrap_err();
    assert_eq!(error.rule, c::error::Rule::CheckRun, "{error:?}");
}

#[test]
fn a_generic_caller_supplies_a_blanket_implementation() {
    // Only A is in scope in forward. Its call to read needs B, whose
    // implementation calls A again after specialization.
    let case: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../litmus-packages/blanket/evaluated.accept.json"
    ))
    .unwrap();
    let source = case["files"]["app/src/lib.prvb"].as_str().unwrap();
    assert_eq!(result(source, "main"), Ok(Val::Int(42)));
}

#[test]
fn array_block_literals() {
    assert_eq!(
        numbers(
            "fn table() -> [f32; 2] { [const { -0.0 }; 2] }
fn main() { let _ = table(); }",
            "table"
        ),
        vec![1 << 31; 2]
    );
    for (element, answer) in [("40 + 2", 42), ("N", 3)] {
        let source = format!(
            "fn fill<const N: usize>() -> [usize; N] {{ [const {{ {element} }}; N] }}
fn table() -> [usize; 3] {{ fill<3>() }}
fn main() {{ let _ = table(); }}"
        );
        assert_eq!(numbers(&source, "table"), vec![answer; 3]);
    }
}

#[test]
fn array_block_values() {
    assert_eq!(
        numbers(
            "struct Entry { n:u32 }
const fn make() -> Entry { Entry { n: 7 } }
fn fill<const N: usize>() -> [Entry; N] { [const { make() }; N] }
fn table() -> [Entry; 3] { fill<3>() }
fn main() { let _ = table(); }",
            "table"
        ),
        vec![7, 7, 7]
    );
}

#[test]
fn array_block_inside_another_run() {
    assert_eq!(
        numbers(
            "const fn seed() -> u32 { 21 }
const fn row() -> [u32; 2] { [const { seed() }; 2] }
fn table() -> [[u32; 2]; 2] { [const { row() }; 2] }
fn main() { let _ = table(); }",
            "table"
        ),
        vec![21; 4]
    );
}

#[test]
fn array_block_inside_an_initializer() {
    let source = "use std::sync::Atomic;
struct Counters<const N: usize> { each: [Atomic<u32>; N] }
impl<const N: usize> Counters<N> {
    const fn new() -> Counters<N> { Counters { each: [const { Atomic::new(7) }; N] } }
}
static FOUR: Counters<4> = Counters::new();
fn main() {}";
    checked::with_program(source, Target::host(), |checked, _| {
        let ir = erase_with(
            &checked,
            Target::host(),
            Specialization::AlwaysSpecialize,
            1,
        )
        .unwrap();
        let words = &ir
            .statics
            .iter()
            .find(|s| s.name.ends_with("::FOUR"))
            .unwrap()
            .init;
        assert_eq!(words, &vec![proverb_erase::Operand::U32(7); 4]);
    })
    .unwrap();
}
