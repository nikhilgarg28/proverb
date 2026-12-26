//! The V0 shift and remainder obligations through the source driver.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

fn diagnose(source: &str) -> Option<String> {
    let w = Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "--pointer-width", "64", "main.prvb"]);
    if out.status.success() {
        return None;
    }
    let message = String::from_utf8(out.stderr)
        .unwrap()
        .replace(&format!("{}/", w.0.display()), "");
    assert!(message.starts_with("error[P0312]"), "{source}\n{message}");
    assert!(!message.contains("compiler"), "{message}");
    Some(message)
}

#[test]
fn left_shift_requires_a_fitting_product_and_remainder_a_nonzero_divisor() {
    for source in [
        "fn f(x: u32, n: u32) -> u32 { x << n }",
        "fn f(x: u32) -> u32 { x << 32 }",
        "fn f(x: u32) -> u32 { 1u32 << (x % 33) }",
        "fn f(x: u32) -> u32 { x % 0 }",
        "fn f(x: u32, n: u32) -> u32 { let mut y = x; y %= n; y }",
        "fn f(x: u32, n: u32) -> u32 { let mut y = x; y <<= n; y }",
        "fn f(x: u32, n: u32) -> u32 needs(Abort) { assert(n < 33); x << n }",
        "fn f(x: u32, n: u32) -> u32 needs(Abort) { let mut c = n; assert(c < 32); c = 32; x << c }",
        "fn f(x: u32, n: u32) -> u32 { let a = x << 1; a >> n }",
        "fn f(x: u32, n: u32) -> u32 { let a = x / 1; a % n }",
        "fn f(x: u32, n: u32) -> u32 needs(@(n < 32)) { x << n }",
        "fn f(x: u32, n: u32) -> u32 needs(Abort) { assert(n < 31); x << n }",
        "fn f(x: u32, n: u32) -> u32 { let a = x >> 1; a % n }",
    ] {
        diagnose(source).expect(source);
    }
    // Right shifts are total, including counts at and beyond the width.
    // A left shift can still fit for a large count when the value is zero.
    for source in [
        "fn f(x: u32, n: u32) -> u32 { x >> n }",
        "fn f(x: u32) -> u32 { x >> 4294967295 }",
        "fn f(x: u32, n: u32) -> u32 { let mut y = x; y >>= n; y }",
        "fn f(x: u32, n: u32) -> u32 { if n < 32 { x } else { x >> n } }",
        "fn f(x: u32, n: u32) -> u32 { if n < 32 { x >> n } else { 0 } }",
        "fn f(x: u32, d: u32) -> u32 needs(Abort) { assert(d != 0); x % d }",
        "fn f(x: u32, d: u32) -> u32 { if d != 0 { x % d } else { 0 } }",
        "fn f(x: u32, d: u32) -> u32 needs(@(d != 0)) { x % d }",
        "fn f() -> u32 { 0u32 << 32 }",
        "fn f() -> u32 { 1u32 << 31 }",
        "fn f(x: u32) -> u32 { 1u32.wrapping_shl(x % 32) }",
        "use std::logical::pow2; fn f(x: u32) -> u32 needs(@(1 * pow2(x % 32) < pow2(32))) { 1u32 << (x % 32) }",
        "use std::logical::pow2; fn f(x: u32, n: u32) -> u32 needs(@(x * pow2(n) < pow2(32))) { x << n }",
    ] {
        assert_eq!(diagnose(source), None, "{source}");
    }
}

/// The search asks which fns are powers of two by reading their bodies.
/// Comparing `5001` with `pow2(5000)` instead overflowed the stack.
#[test]
fn a_large_literal_beside_a_power_of_two_is_refused_not_computed() {
    let source = "fn f(x: u32, n: u32, k: u32) -> (r: u32) needs(@(x > 5000)) gives(@(r > 5000)) { let _sum = x.wrapping_add(k); x >> n }";
    let message = diagnose(source).expect("a shift can fall below the bound");
    assert!(
        message.contains("cannot prove the function's guarantee"),
        "{message}"
    );
}

#[test]
fn rendered_shift_and_remainder_diagnostics() {
    for (file, source) in [
        ("shift", "fn shift(x: u32, n: u32) -> u32 { x << n }"),
        ("shift8", "fn shift(x: i8, n: u32) -> i8 { x << n }"),
        ("signed-remainder", "fn rem(x: i64) -> i64 { x % -1 }"),
        ("remainder", "fn rem(x: u32, d: u32) -> u32 { x % d }"),
        (
            "remainder-result",
            "fn wrong() -> (r: i8) gives(@(r === 2)) {\n    -7i8 % 3i8\n}",
        ),
    ] {
        let actual = diagnose(source).unwrap();
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("tests/integer-{file}.stderr"));
        if std::env::var_os("RECORD_INTEGER_DIAGNOSTICS").is_some() {
            std::fs::write(&path, format!("{}\n", actual.trim_end())).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(path).unwrap().trim_end(),
            actual.trim_end()
        );
    }
}

/// The run-time operations' facts are exactly those of `ops.result-facts`:
/// nothing stronger, and only from a proof that the divisor is not zero.
#[test]
fn a_quotient_by_a_variable_gives_only_what_holds() {
    for (source, message) in [
        (
            "fn f(a: u32, m: u32) -> (r: u32) needs(@(m != 0)) gives(@(r + 1 < m)) { a % m }",
            "cannot prove the function's guarantee at this return",
        ),
        (
            "fn f(a: u32, m: u32) -> (r: u32) needs(@(m != 0)) gives(@(r < a)) { a / m }",
            "cannot prove the function's guarantee at this return",
        ),
        (
            "fn f(a: u32, m: u32, h: @(m != 1)) -> u32 { (a % m) by h }",
            "this term does not prove `b != 0`",
        ),
        (
            "fn f(a: u32, m: u32) -> u32 { let mut d = a; d /= m; d }",
            "cannot prove `b != 0`",
        ),
    ] {
        let actual = diagnose(source).expect(source);
        assert!(actual.contains(message), "{source}\n{actual}");
    }
}

/// `x & y` is at most each operand and nothing smaller, and a signed one is
/// not bounded so.
#[test]
fn a_mask_gives_only_what_holds() {
    for source in [
        "fn f(x: u32) -> (r: u32) gives(@(r < 15)) { x & 15 }",
        "fn f(x: u32, m: u32) -> (r: u32) needs(@(m > 0)) gives(@(r < m)) { x & m }",
        "fn f(x: i32, y: i32) -> (r: i32) gives(@(r <= x)) { x & y }",
    ] {
        let actual = diagnose(source).expect(source);
        let message = "cannot prove the function's guarantee at this return";
        assert!(actual.contains(message), "{source}\n{actual}");
    }
}

#[test]
fn full_width_shift_and_signed_remainder_proofs() {
    for (ty, bits) in [
        ("u8", 8),
        ("i8", 8),
        ("u16", 16),
        ("i16", 16),
        ("u32", 32),
        ("i32", 32),
        ("u64", 64),
        ("i64", 64),
        ("usize", 64),
        ("isize", 64),
    ] {
        let bad = format!("fn f(x: {ty}, n: u32) -> {ty} {{ x << n }}");
        let message = diagnose(&bad).unwrap();
        let width = if ty.ends_with("size") {
            "usize::BITS".to_owned()
        } else {
            bits.to_string()
        };
        let exponent = if ty.starts_with('i') {
            format!("{width} - 1")
        } else {
            width.clone()
        };
        assert!(
            message.contains(&format!("a * pow2(b) < pow2({exponent})")),
            "{message}"
        );
        assert!(
            diagnose(&format!(
                "fn f(x: {ty}, n: u32) -> {ty} needs(Abort) {{ assert(n < {bits}); x >> n }}"
            ))
            .is_none()
        );
        assert!(diagnose(&format!("fn f(x: {ty}) -> {ty} {{ x >> {bits} }}")).is_none());
        if ty.starts_with('i') {
            let min = -(1i128 << (bits - 1));
            let bad = format!("fn f(x: {ty}) -> {ty} {{ x % -1 }}");
            let message = diagnose(&bad).unwrap();
            assert!(message.contains("b != 0 && !(a == -pow2("), "{message}");
            assert!(
                diagnose(&format!(
                    "fn f(x: {ty}) -> {ty} needs(Abort) {{ assert(x != {min}); x % -1 }}"
                ))
                .is_none()
            );
            assert!(diagnose(&format!("fn f(x: {ty}) -> {ty} {{ x % 2 }}")).is_none());
        }
    }
}

#[test]
fn signed_remainder_proofs_cannot_be_reused_after_mutation() {
    for source in [
        "fn f(x: i8) -> i8 needs(Abort) { let mut a = x; assert(a != -128); a = -128; a % -1 }",
        "fn f(x: i8, d: i8) -> i8 needs(Abort) { let mut b = d; assert(b != 0); assert(b != -1); b = -1; x % b }",
    ] {
        let message = diagnose(source).unwrap();
        assert!(message.contains("b != 0 && !(a == -pow2("), "{message}");
    }
}

#[test]
fn wide_operations_require_their_exact_proofs() {
    let diagnostic = diagnose("fn f(n: u128, k: u32) -> u128 { n << k }").unwrap();
    assert!(
        diagnostic.contains("a * pow2(b) < pow2(128)"),
        "{diagnostic}"
    );
    let diagnostic = diagnose("fn f(n: i128) -> i128 { n % -1 }").unwrap();
    assert!(
        diagnostic.contains("b != 0 && !(a == -pow2("),
        "{diagnostic}"
    );
    assert!(diagnose("fn f(n: i128) -> i128 needs(Abort) { assert(n != -170141183460469231731687303715884105728); n % -1 }").is_none());
}
