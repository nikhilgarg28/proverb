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
    compare_with_c_portable(source, expected, false);
}

fn compare_with_c_portable(source: &str, expected: &str, portable_int128: bool) {
    let original = elaborate(source);
    let specialized = Specialized::new(&original).unwrap();
    for program in [&original, specialized.program()] {
        for optimize in [false, true] {
            assert_eq!(
                proverb_testkit::run_program(program, optimize, true).unwrap(),
                expected,
                "C optimize={optimize}"
            );
            if portable_int128 {
                assert_eq!(
                    proverb_testkit::run_program_portable_int128(program, optimize, true).unwrap(),
                    expected,
                    "portable C optimize={optimize}"
                );
            }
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

#[test]
fn all_integer_widths_signedness_and_target_types() {
    for ty in [
        "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize",
    ] {
        let signed = ty.starts_with('i');
        let bits = match ty {
            "usize" | "isize" => 64,
            _ => ty[1..].parse::<u32>().unwrap(),
        };
        let max = (1i128 << (bits - u32::from(signed))) - 1;
        let min = if signed { -(1i128 << (bits - 1)) } else { 0 };
        let last = bits - 1;
        let sign_checks = if signed {
            format!(
                "let neg: {ty} = -43; assert(neg / 2 == -21); assert(neg % 2 == -1); assert(neg / -2 == 21); assert(neg % -2 == -1); assert(neg >> 1 == -22); assert(-neg == 43); assert(!neg == 42); assert(neg < 0); assert(neg != 0); assert(neg == -43); assert((neg << 1) == -86); assert((lo >> {last}u32) == -1); assert((lo << 1u32) == 0); assert((1{ty} << {last}u32) == lo);"
            )
        } else {
            format!(
                "assert(!0{ty} == {max}); assert((hi << 1) == {minus});",
                minus = max - 1
            )
        };
        compare(
            &format!(
                r#"
fn id<T: Copy>(x: T) -> T {{ x }}
fn math<T>(owner: &T, x: {ty}) -> {ty} {{ let mut a = x; a += 1; a *= 2; a -= 2; a /= 2; a %= 100; a <<= 1; a >>= 1; a &= 63; a |= 0; a ^= 0; a }}
fn main() -> u32 {{
    let hi: {ty} = {max}; let lo: {ty} = {min};
    let owner = true; assert(math(&owner, id(42{ty})) == 42); assert((hi >> {last}u32) == {top});
    assert((lo | hi) == {all}); assert((hi ^ hi) == 0); assert((hi & 1) == 1);
    assert((hi << 0u32) == hi); assert((hi >> 0u32) == hi);
    {sign_checks}
    42
}}
"#,
                last = bits - 1,
                top = if signed { 0 } else { 1 },
                all = if signed { -1 } else { max }
            ),
            "returns 42",
        );
    }
}

#[test]
fn checked_arithmetic_aborts_at_every_width() {
    for ty in [
        "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize",
    ] {
        let signed = ty.starts_with('i');
        let bits = match ty {
            "usize" | "isize" => 64,
            _ => ty[1..].parse::<u32>().unwrap(),
        };
        let max = (1i128 << (bits - u32::from(signed))) - 1;
        let min = if signed { -(1i128 << (bits - 1)) } else { 0 };
        let mut expressions = vec![
            format!("x + 1{ty}"),
            format!("y - 1{ty}"),
            format!("x * 2{ty}"),
        ];
        if signed {
            expressions.extend([format!("y / -1{ty}"), "-y".into()]);
        }
        for expression in expressions {
            compare(
                &format!(
                    "fn f(x: {ty}, y: {ty}) -> {ty} {{ {expression} }} fn main() -> {ty} {{ f({max}, {min}) }}"
                ),
                "aborts",
            );
        }
    }
}

#[test]
fn arithmetic_reads_the_left_operand_before_rhs_effects() {
    for ty in ["u32", "i64", "usize"] {
        compare(
            &format!(
                r#"
fn reset(x: &mut {ty}) -> {ty} {{ x = 100; 2 }}
fn main() -> u32 {{
  let mut x: {ty} = 40;
  assert(x + reset(&mut x) == 42);
  x = 40; x += reset(&mut x); assert(x == 42);
  x = 1; assert(x < reset(&mut x));
  42
}}
"#
            ),
            "returns 42",
        );
    }
}

#[test]
fn wide_integer_arithmetic_preserves_both_limbs() {
    compare_with_c_portable(
        "fn main() -> bool { 18446744073709551616u128 < 18446744073709551617u128 }",
        "returns true",
        true,
    );
    compare_with_c_portable(
        r#"
struct Wide { n: u128 }
fn from_copy<T: Copy>(n: T) -> T { n }
fn divide(n: u128, d: u128) -> u128 {
    assert(d != 0);
    n / d + n % d
}
fn signed_ops(n: i128, d: i128) -> i128 {
    assert(d != 0);
    assert(d != -1);
    n / d + n % d
}
fn main() -> u128 {
    let high = 1u128 << 127;
    let mut x = Wide { n: from_copy(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) };
    assert(x.n > high);
    assert(divide(x.n, high) == high);
    assert(signed_ops(-18446744073709551617, -2) == 9223372036854775807);
    let min = -170141183460469231731687303715884105728i128;
    assert((min >> 127) == -1);
    assert((1i128 << 127) == min);
    assert(min * 1 == min);
    assert((!min) == 170141183460469231731687303715884105727);
    assert((!x.n) == 0);
    x.n ^= 3;
    x.n |= 1;
    x.n += 2;
    x.n
}
"#,
        "returns 340282366920938463463374607431768211455",
        true,
    );
}

#[test]
fn wide_checked_operations_abort_without_wrapping() {
    for (ty, lhs, rhs, op) in [
        ("u128", "340282366920938463463374607431768211455", "1", "+"),
        ("u128", "0", "1", "-"),
        ("u128", "18446744073709551616", "18446744073709551616", "*"),
        ("u128", "170141183460469231731687303715884105727", "3", "*"),
        (
            "i128",
            "-170141183460469231731687303715884105728",
            "-1",
            "*",
        ),
        (
            "i128",
            "-170141183460469231731687303715884105728",
            "-1",
            "/",
        ),
    ] {
        let guard = if op == "/" { "assert(b != 0);" } else { "" };
        compare_with_c_portable(
            &format!(
                "fn f(a: {ty}, b: {ty}) -> {ty} {{ {guard} a {op} b }} fn main() -> {ty} {{ f({lhs}, {rhs}) }}"
            ),
            "aborts",
            true,
        );
    }
}

#[test]
fn portable_wide_arithmetic_matches_full_width_oracles() {
    use std::fmt::Write;
    let mut source = String::from(
        r#"
fn unsigned_div(a: u128, b: u128, quotient: u128, remainder: u128) {
    assert(b != 0);
    assert(a / b == quotient);
    assert(a % b == remainder);
}
fn signed_div(a: i128, b: i128, quotient: i128, remainder: i128) {
    assert(b != 0);
    assert(b != -1);
    assert(a / b == quotient);
    assert(a % b == remainder);
}
fn product(a: u128, b: u128, expected: u128) { assert(a * b == expected); }
fn shifts(a: u128, b: i128, n: u32, left: u128, right: u128, arithmetic: i128) {
    assert(n < 128);
    assert(a << n == left);
    assert(a >> n == right);
    assert(b >> n == arithmetic);
}
fn main() -> u32 {
"#,
    );
    let mut seed = 127_841u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for i in 0..36 {
        let a = (u128::from(next()) << 64) | u128::from(next());
        let b = match i % 3 {
            0 => u128::from(next() | 1),
            1 => (u128::from(next()) << 64) | u128::from(next() | 1),
            _ => 1,
        };
        writeln!(source, "    unsigned_div({a}, {b}, {}, {});", a / b, a % b).unwrap();
        let b = if i % 2 == 0 {
            b as i128
        } else {
            (b as i128).wrapping_neg()
        };
        let a_signed = a as i128;
        if b != -1 {
            writeln!(
                source,
                "    signed_div({a_signed}, {b}, {}, {});",
                a_signed / b,
                a_signed % b
            )
            .unwrap();
        }
        let a_word = u128::from(next());
        let b_word = u128::from(next());
        writeln!(
            source,
            "    product({a_word}, {b_word}, {});",
            a_word * b_word
        )
        .unwrap();
        let n = [0, 1, 63, 64, 65, 127][i % 6];
        writeln!(
            source,
            "    shifts({a}, {a_signed}, {n}, {}, {}, {});",
            a << n,
            a >> n,
            a_signed >> n
        )
        .unwrap();
    }
    source.push_str("    42\n}\n");
    let program = elaborate(&source);
    for optimize in [false, true] {
        assert_eq!(
            proverb_testkit::run_program_portable_int128(&program, optimize, true).unwrap(),
            "returns 42"
        );
    }
}

#[test]
fn public_headers_and_trusted_bindings_keep_wide_layouts_private() {
    let source = elaborate(
        r#"
fn wide() -> u128 { 18446744073709551616u128 }
pub extern fn answer() -> u32 { if wide() == 18446744073709551616u128 { 42 } else { 0 } }
"#,
    );
    let mut ir = proverb_erase::erase(&proverb_erase::Checked::new(&source).unwrap(), 1).unwrap();
    let header = proverb_backend_c::header(&ir).unwrap();
    assert!(header.contains("uint32_t answer(void)"));
    for private in ["pv_i128", "pv_u128", "PROVERB_FORCE_PORTABLE_INT128"] {
        assert!(!header.contains(private), "{header}");
    }
    let c = proverb_backend_c::emit(&ir, &proverb_backend_c::Options::default()).unwrap();
    let c = format!(
        r#"
#undef __SIZEOF_INT128__
{c}
#ifdef PV_HAS_NATIVE_INT128
#error "private selection macro escaped"
#endif
int main(void) {{ puts(answer() == 42 ? "correct" : "incorrect"); return 0; }}
"#
    );
    assert_eq!(proverb_testkit::run_c(&c, true, true).unwrap(), "correct");
    let wide = ir.functions.iter_mut().find(|f| f.name == "wide").unwrap();
    wide.body = None;
    wide.statements.clear();
    let mut options = proverb_backend_c::Options::default();
    options.bindings.insert(
        "wide".into(),
        proverb_backend_c::Binding::External("host_wide".into()),
    );
    let err = proverb_backend_c::emit(&ir, &options).unwrap_err();
    assert!(
        err.contains("private 128-bit integer representation"),
        "{err}"
    );
}
