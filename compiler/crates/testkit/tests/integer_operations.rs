//! Source operations, including dictionary bodies, compared across all backends.
use proverb_core::generics::specialize::Specialized;
use proverb_resolve::{PackageSource, resolve};

fn elaborate(text: &str) -> proverb_core::Program {
    let resolved = resolve(vec![PackageSource {
        name: "integer_operations".into(),
        standard: false,
        shown_under: "integer_operations".into(),
        files: vec![("main.prvb".into(), text.into())],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let output = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(output.diags.is_empty(), "{}", output.render(&resolved));
    proverb_core::check_program(&output.program).unwrap();
    output.program
}

fn compare(source: &str, expected: &str) {
    let original = elaborate(source);
    let specialized = Specialized::new(&original).unwrap();
    for program in [&original, specialized.program()] {
        for optimize in [false, true] {
            assert_eq!(
                proverb_testkit::run_program(program, optimize, true).unwrap(),
                expected,
                "C optimize={optimize}"
            );
            assert_eq!(
                proverb_testkit::run_cranelift(program, optimize).unwrap(),
                expected,
                "Cranelift optimize={optimize}"
            );
            assert_eq!(
                proverb_testkit::run_llvm(program, optimize).unwrap(),
                expected,
                "LLVM optimize={optimize}"
            );
        }
    }
}

#[test]
fn integer_operations_from_source() {
    compare(
        r#"
struct Word { value: u32 }
fn bits<T>(owner: &T, x: u32, count: u32) -> u32 {
    assert(count < 32);
    ((x << count) | (x >> count)) ^ !x
}
fn modulo_shift(n: u32) -> u32 { 1u32 << (n % 32) }
fn ackermann(n: u32) -> u32 {
    assert(n < 13);
    (8u32 << n) - 3
}
fn reset(n: &mut u32) -> u32 { n = 0; 1 }
fn parity(n: u32) -> bool { (n & 1) == (n % 2) }
fn remainder(n: u32, divisor: u32) -> u32 {
    if divisor != 0 { n % divisor } else { 0 }
}
fn main() -> u32 {
    let mut before = 8u32;
    let saved = before | reset(&mut before);
    assert(saved == 9);
    before = 8;
    before |= reset(&mut before);
    assert(before == 9);
    assert(modulo_shift(63) == 2147483648);
    assert(ackermann(9) == 4093);
    assert(remainder(4294967295, 31) == 3);
    assert(remainder(17, 0) == 0);
    assert(parity(4294967295));
    assert((1u32 << 31) == 2147483648);
    assert((2147483648u32 << 1) == 0);
    assert((4294967295u32 << 1) == 4294967294);
    assert((2147483648u32 >> 31) == 1);
    assert(!0u32 == 4294967295);
    assert(!4294967295u32 == 0);
    let mut word = Word { value: 4294967295 };
    word.value &= 255;
    word.value |= 256;
    word.value ^= 3;
    word.value <<= 1;
    word.value >>= 2;
    word.value %= 31;
    assert(word.value == 6);
    let mut n = 4294967295u32;
    n &= 255; n |= 256; n ^= 3; n <<= 1; n >>= 2; n %= 31;
    assert(n == word.value);
    let mut alias = &mut word.value;
    alias <<= 1;
    assert(alias == 12);
    let yes = true; let no = false;
    assert(bits(&yes, 2147483648, 31) == 2147483646);
    assert(bits(&no, 4294967295, 0) == 4294967295);
    42
}
"#,
        "returns 42",
    );
}

#[test]
fn boolean_bits_are_eager_and_keep_boolean_results() {
    compare(
        r#"
fn tick(count: &mut u32, value: bool) -> bool { count = count + 1; value }
fn main() -> u32 {
    let mut count = 0u32;
    assert(!(false & tick(&mut count, true)));
    assert(true | tick(&mut count, false));
    assert(true ^ tick(&mut count, false));
    assert(count == 3);
    let mut b = true;
    b &= tick(&mut count, false);
    b |= tick(&mut count, true);
    b ^= tick(&mut count, true);
    assert(!b);
    assert(count == 6);
    42
}
"#,
        "returns 42",
    );
}

#[test]
fn explicit_checks_abort_before_invalid_operations() {
    for source in [
        "fn shift(n: u32) -> u32 { assert(n < 32); 1u32 << n } fn main() -> u32 { shift(32) }",
        "fn rem(d: u32) -> u32 { assert(d != 0); 7u32 % d } fn main() -> u32 { rem(0) }",
    ] {
        compare(source, "aborts");
    }
}
