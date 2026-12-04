use proverb_resolve::{PackageSource, resolve};

#[test]
fn borrowed_text_preserves_utf8_byte_lengths() {
    let text = include_str!("borrowed_text.prvb");
    let resolved = resolve(vec![PackageSource {
        name: "borrowed_text".into(),
        standard: false,
        shown_under: "borrowed_text".into(),
        files: vec![("main.prvb".into(), text.into())],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let output = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(output.diags.is_empty(), "{}", output.render(&resolved));
    for optimized in [false, true] {
        assert_eq!(
            proverb_testkit::run_program(&output.program, optimized, true).unwrap(),
            "returns 42"
        );
        assert_eq!(
            proverb_testkit::run_cranelift(&output.program, optimized).unwrap(),
            "returns 42"
        );
        assert_eq!(
            proverb_testkit::run_llvm(&output.program, optimized).unwrap(),
            "returns 42"
        );
    }
}
