use proverb_resolve::{PackageSource, resolve};
use proverb_syntax::{Code, Source};

fn diagnose(source: &str) -> Option<(Code, String)> {
    let resolved = resolve(vec![PackageSource {
        name: "integers".into(),
        standard: false,
        shown_under: "integers".into(),
        files: vec![("main.prvb".into(), source.into())],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let output = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(output.diags.is_empty(), "{}", output.render(&resolved));
    proverb_elab::check_core(&resolved, &output).map(|(file, diagnostic)| {
        let file = resolved.world.file(file);
        (
            diagnostic.code,
            proverb_syntax::render_text(&Source::new(&file.path, &file.text), &diagnostic),
        )
    })
}

#[test]
fn requires_current_strict_shift_bound_and_nonzero_divisor() {
    for source in [
        "fn f(x: u32, n: u32) -> u32 { x << n }",
        "fn f(x: u32, n: u32) -> u32 { x >> n }",
        "fn f(x: u32) -> u32 { x << 32 }",
        "fn f(x: u32) -> u32 { 1u32 << (x % 33) }",
        "fn f(x: u32) -> u32 { x >> 4294967295 }",
        "fn f(x: u32) -> u32 { x % 0 }",
        "fn f(x: u32, n: u32) -> u32 { let mut y = x; y %= n; y }",
        "fn f(x: u32, n: u32) -> u32 { let mut y = x; y <<= n; y }",
        "fn f(x: u32, n: u32) -> u32 { let mut y = x; y >>= n; y }",
        "fn f(x: u32, n: u32) -> u32 { assert(n < 33); x << n }",
        "fn f(x: u32, n: u32) -> u32 { if n < 32 { x } else { x >> n } }",
        "fn f(x: u32, n: u32) -> u32 { let mut c = n; assert(c < 32); c = 32; x << c }",
        "fn f(x: u32, n: u32) -> u32 { let a = x << 1; a >> n }",
        "fn f(x: u32, n: u32) -> u32 { let a = x / 1; a % n }",
    ] {
        let (code, message) = diagnose(source).expect(source);
        assert_eq!(
            code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{source}\n{message}"
        );
        assert!(!message.contains("compiler"), "{message}");
    }
    for source in [
        "fn f(x: u32, n: u32) -> u32 needs(@(n < 32)) { x << n }",
        "fn f(x: u32) -> u32 { 1u32 << (x % 32) }",
        "fn f(x: u32, n: u32) -> u32 { if n < 32 { x >> n } else { 0 } }",
        "fn f(x: u32, n: u32) -> u32 { assert(n < 31); x << n }",
        "fn f(x: u32, d: u32) -> u32 { assert(d != 0); x % d }",
        "fn f(x: u32, d: u32) -> u32 { if d != 0 { x % d } else { 0 } }",
        "fn f(x: u32, d: u32) -> u32 needs(@(d != 0)) { x % d }",
    ] {
        assert!(diagnose(source).is_none(), "{source}");
    }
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
        let (_, actual) = diagnose(source).unwrap();
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("tests/integer-{file}.stderr"));
        if std::env::var_os("RECORD_INTEGER_DIAGNOSTICS").is_some() {
            std::fs::write(&path, &actual).unwrap();
        }
        assert_eq!(std::fs::read_to_string(path).unwrap(), actual);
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
        let (_, message) = diagnose(&bad).unwrap();
        assert!(message.contains(&format!("n < {bits}")), "{message}");
        assert!(
            diagnose(&format!(
                "fn f(x: {ty}, n: u32) -> {ty} {{ assert(n < {bits}); x >> n }}"
            ))
            .is_none()
        );
        assert!(diagnose(&format!("fn f(x: {ty}) -> {ty} {{ x >> {bits} }}")).is_some());
        if ty.starts_with('i') {
            let min = -(1i128 << (bits - 1));
            let bad = format!("fn f(x: {ty}) -> {ty} {{ x % -1 }}");
            let (_, message) = diagnose(&bad).unwrap();
            assert!(
                message.contains("cannot exclude signed remainder overflow"),
                "{message}"
            );
            assert!(
                diagnose(&format!(
                    "fn f(x: {ty}) -> {ty} {{ assert(x != {min}); x % -1 }}"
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
        "fn f(x: i8) -> i8 { let mut a = x; assert(a != -128); a = -128; a % -1 }",
        "fn f(x: i8, d: i8) -> i8 { let mut b = d; assert(b != 0); assert(b != -1); b = -1; x % b }",
    ] {
        let (code, message) = diagnose(source).unwrap();
        assert_eq!(code, proverb_elab::codes::PROOF_NOT_FOUND, "{message}");
        assert!(message.contains("signed remainder overflow"), "{message}");
    }
}

#[test]
fn wide_operations_require_their_exact_proofs() {
    let (_, diagnostic) = diagnose("fn f(n: u128, k: u32) -> u128 { n << k }").unwrap();
    assert!(diagnostic.contains("k < 128"), "{diagnostic}");
    let (_, diagnostic) = diagnose("fn f(n: i128) -> i128 { n % -1 }").unwrap();
    assert!(
        diagnostic.contains("cannot exclude signed remainder overflow"),
        "{diagnostic}"
    );
    assert!(diagnose("fn f(n: i128) -> i128 { assert(n != -170141183460469231731687303715884105728); n % -1 }").is_none());
}
