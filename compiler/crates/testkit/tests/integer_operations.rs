#[path = "common/source.rs"]
mod source;
use source::compare as compare_with_c_portable;

fn compare(source: &str, expected: &str) {
    compare_with_c_portable(source, expected, false);
}

#[test]
fn integer_operations_from_source() {
    compare(
        r#"
struct Word { value: u32 }
fn trim_word(word: &mut Word) needs(&Abort) {
    assert(word.value == 508);
    word.value <<= 1;
    word.value >>= 2;
    word.value %= 31;
}
fn trim(n: &mut u32) needs(&Abort) {
    assert(n == 508);
    n <<= 1; n >>= 2; n %= 31;
}
fn bits<T>(owner: &T, x: u32, count: u32) -> u32 needs(&Abort) {
    assert(count < 32);
    ((x.wrapping_shl(count)) | (x >> count)) ^ !x
}
fn modulo_shift(n: u32) -> u32 { 1u32.wrapping_shl(n % 32) }
fn ackermann(n: u32) -> u32 needs(&Abort) {
    assert(n < 13);
    8u32.wrapping_shl(n).wrapping_sub(3)
}
fn reset(n: &mut u32) -> u32 { n = 0; 1 }
fn parity(n: u32) -> bool { (n & 1) == (n % 2) }
fn remainder(n: u32, divisor: u32) -> u32 {
    if divisor != 0 { n % divisor } else { 0 }
}
fn main() -> u32 needs(Abort) {
    let mut before = 8u32;
    let saved = before | reset(&mut before);
    assert(saved == 9);
    before = 8;
    before |= reset(&mut before);
    assert(before == 1);
    assert(modulo_shift(63) == 2147483648);
    assert(ackermann(9) == 4093);
    assert(remainder(4294967295, 31) == 3);
    assert(remainder(17, 0) == 0);
    assert(parity(4294967295));
    assert((1u32 << 31) == 2147483648);
    assert((2147483648u32.wrapping_shl(1)) == 0);
    assert((4294967295u32.wrapping_shl(1)) == 4294967294);
    assert((2147483648u32 >> 31) == 1);
    assert(!0u32 == 4294967295);
    assert(!4294967295u32 == 0);
    let mut word = Word { value: 4294967295 };
    word.value &= 255;
    word.value |= 256;
    word.value ^= 3;
    trim_word(&mut word);
    assert(word.value == 6);
    let mut n = 4294967295u32;
    n &= 255; n |= 256; n ^= 3; trim(&mut n);
    assert(n == word.value);
    let mut alias = &mut word.value;
    assert(alias == 6); alias <<= 1;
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
fn tick(count: &mut u32, value: bool) -> bool { count = count.wrapping_add(1); value }
fn main() -> u32 needs(Abort) {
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
        "fn shift(n: u32) -> u32 needs(Abort) { assert(n < 32); 1u32.wrapping_shl(n) } fn main() -> u32 needs(Abort) { shift(32) }",
        "fn rem(d: u32) -> u32 needs(Abort) { assert(d != 0); 7u32 % d } fn main() -> u32 needs(Abort) { rem(0) }",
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
                "let neg: {ty} = -43; assert(neg / 2 == -21); assert(neg % 2 == -1); assert(neg / -2 == 21); assert(neg % -2 == -1); assert(neg >> 1 == -22); assert(-neg == 43); assert(!neg == 42); assert(neg < 0); assert(neg != 0); assert(neg == -43); assert((neg << 1) == -86); assert((lo >> {last}u32) == -1); assert((lo.wrapping_shl(1u32)) == 0); assert((1{ty}.wrapping_shl({last}u32)) == lo);"
            )
        } else {
            format!(
                "assert(!0{ty} == {max}); assert((hi.wrapping_shl(1)) == {minus});",
                minus = max - 1
            )
        };
        compare(
            &format!(
                r#"
fn id<T: Copy>(x: T) -> (r: T) gives(@(r === x)) {{ x }}
// Two functions: one chain of every compound operator would take more
// facts than `linear` considers (`logic.hole.linear.facts`).
fn arith(x: {ty}) -> (r: {ty}) needs(&Abort, @(x === 42)) gives(@(r === 42)) {{
    let mut a = x;
    a += 1; assert(a == 43);
    a *= 2; assert(a == 86);
    a -= 2; a /= 2; a %= 100; assert(a == 42);
    a
}}
fn math<T>(owner: &T, x: {ty}) -> {ty} needs(&Abort, @(x === 42)) {{
    let mut a = arith(x);
    a <<= 1; a >>= 1;
    a &= 63; a |= 0; a ^= 0;
    a
}}
fn main() -> u32 needs(Abort) {{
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
    let mut programs = Vec::new();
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
        let checked = |op: &str| format!("let (r, overflow) = {op}; assert(!overflow); r");
        let mut expressions = vec![
            checked("x.overflowing_add(1)"),
            checked("y.overflowing_sub(1)"),
            checked("x.overflowing_mul(2)"),
        ];
        if signed {
            expressions.extend([
                format!("assert(y != {min}); y / -1"),
                format!("assert(y != {min}); -y"),
            ]);
        }
        for expression in expressions {
            programs.push((
                format!("{ty}: {expression}"),
                format!(
                    "fn f(x: {ty}, y: {ty}) -> {ty} needs(Abort) {{ {expression} }} fn main() -> {ty} needs(Abort) {{ f({max}, {min}) }}"
                ),
            ));
        }
    }
    // Every program runs, several at a time, and each failure is reported.
    let failed = proverb_resolve::in_parallel(programs.len(), 0, |i| {
        let (name, source) = &programs[i];
        std::panic::catch_unwind(|| compare(source, "aborts"))
            .is_err()
            .then_some(name)
    });
    let failed: Vec<_> = failed.into_iter().flatten().collect();
    assert!(failed.is_empty(), "failed: {failed:#?}");
}

#[test]
fn an_operator_runs_left_to_right_and_an_assignment_its_right_side_first() {
    for ty in ["u32", "i64", "usize"] {
        compare(
            &format!(
                r#"
fn reset(x: &mut {ty}) -> (r: {ty}) gives(@(r === 2), @(final!(x) === 100)) {{ x = 100; 2 }}
fn main() -> u32 needs(Abort) {{
  let mut x: {ty} = 40;
  assert(x + reset(&mut x) == 42);
  x = 40; x += reset(&mut x); assert(x == 102);
  x = 1; assert(x < reset(&mut x));
  42
}}
"#
            ),
            "returns 42",
        );
    }
}

// Distinct halves make the byte order visible to the observation harness.
#[test]
fn wide_results_have_target_byte_order() {
    compare_with_c_portable(
        "fn main() -> u128 { 18446744073709551618u128 }",
        "returns 18446744073709551618",
        true,
    );
    compare_with_c_portable(
        "fn main() -> i128 { -18446744073709551618i128 }",
        "returns -18446744073709551618",
        true,
    );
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
fn from_copy<T: Copy>(n: T) -> (r: T) gives(@(r === n)) { n }
fn divide(n: u128, d: u128) -> u128 needs(&Abort) {
    assert(d != 0);
    (n / d).wrapping_add(n % d)
}
fn signed_ops(n: i128, d: i128) -> i128 needs(&Abort) {
    assert(d != 0);
    assert(d != -1);
    (n / d).wrapping_add(n % d)
}
fn main() -> u128 needs(Abort) {
    let high = 1u128 << 127;
    let mut x = Wide { n: from_copy(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) };
    assert(x.n > high);
    assert(divide(x.n, high) == high);
    assert(signed_ops(-18446744073709551617, -2) == 9223372036854775807);
    let min = -170141183460469231731687303715884105728i128;
    assert((min >> 127) == -1);
    assert((1i128.wrapping_shl(127)) == min);
    let (product, overflow) = min.overflowing_mul(1);
    assert(!overflow); assert(product == min);
    assert((!min) == 170141183460469231731687303715884105727);
    assert((!x.n) == 0);
    x.n ^= 3;
    x.n |= 1;
    assert(x.n == 340282366920938463463374607431768211453); x.n += 2;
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
        let expression = match op {
            "/" => "assert(b != 0); if b == -1 { assert(a != -170141183460469231731687303715884105728); a / b } else { a / b }".to_string(),
            op => {
                let method = match op { "+" => "add", "-" => "sub", "*" => "mul", _ => unreachable!() };
                format!("let (r, overflow) = a.overflowing_{method}(b); assert(!overflow); r")
            }
        };
        compare_with_c_portable(
            &format!(
                "fn f(a: {ty}, b: {ty}) -> {ty} needs(Abort) {{ {expression} }} fn main() -> {ty} needs(Abort) {{ f({lhs}, {rhs}) }}"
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
fn unsigned_div(a: u128, b: u128, quotient: u128, remainder: u128) needs(&Abort) {
    assert(b != 0);
    assert(a / b == quotient);
    assert(a % b == remainder);
}
fn signed_div(a: i128, b: i128, quotient: i128, remainder: i128) needs(&Abort) {
    assert(b != 0);
    assert(b != -1);
    assert(a / b == quotient);
    assert(a % b == remainder);
}
fn product(a: u128, b: u128, expected: u128) needs(&Abort) { let (p, overflow) = a.overflowing_mul(b); assert(!overflow); assert(p == expected); }
fn shifts(a: u128, b: i128, n: u32, left: u128, right: u128, arithmetic: i128) needs(&Abort) {
    assert(n < 128);
    assert(a.wrapping_shl(n) == left);
    assert(a >> n == right);
    assert(b >> n == arithmetic);
}
fn main() -> u32 needs(Abort) {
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
    compare_with_c_portable(&source, "returns 42", true);
}

#[test]
fn made_wide_and_signed_integers() {
    compare_with_c_portable("const fn make() -> (i8, i64, i128, u128) {
    (-7, -9223372036854775808, -170141183460469231731687303715884105728, 0xabcd_1234_5678_9999_ffff_0000_0000_0001)
}
static mut X: (i8, i64, i128, u128) = make();
fn main() -> u32 needs(Globals) {
    let Some(s) = X.acquire() else { return 1; };
    let (a,b,c,d) = (s.get().0, s.get().1, s.get().2, s.get().3);
    X.release(s);
    if a == -7 && b == -9223372036854775808
        && c == -170141183460469231731687303715884105728
        && d == 0xabcd_1234_5678_9999_ffff_0000_0000_0001 { 42 } else { 2 }
}", "returns 42", true);
}
