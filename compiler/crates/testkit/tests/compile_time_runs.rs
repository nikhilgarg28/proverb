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
