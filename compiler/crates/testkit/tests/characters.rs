use proverb_resolve::{PackageSource, resolve};

#[test]
fn characters_preserve_scalar_values_in_all_backends() {
    let text = r#"
fn checked(n: u32) -> char needs(@(n < 0xD800)) { char::from(n) }
fn code(c: char) -> (r: u32) gives(@(r <= 0x10FFFF)) { c as u32 }
fn roundtrip(c: char) -> char { char::from(c as u32) }
fn main() -> u32 {
    assert(checked(65) == 'A');
    assert(roundtrip('\u{10_FFFF}') == '\u{10_FFFF}');
    assert(code('😀') == 0x1F600);
    assert('\n' as u32 == 10);
    assert(b'\xFF' == 255u8);
    assert('a' < 'é');
    char::from(42) as u32
}
"#;
    let resolved = resolve(vec![PackageSource {
        name: "characters".into(),
        standard: false,
        shown_under: "characters".into(),
        files: vec![("main.prvb".into(), text.into())],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let result = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(result.diags.is_empty(), "{}", result.render(&resolved));
    for optimize in [false, true] {
        assert_eq!(
            proverb_testkit::run_program(&result.program, optimize, true).unwrap(),
            "returns 42"
        );
        assert_eq!(
            proverb_testkit::run_cranelift(&result.program, optimize).unwrap(),
            "returns 42"
        );
        assert_eq!(
            proverb_testkit::run_llvm(&result.program, optimize).unwrap(),
            "returns 42"
        );
    }
}
