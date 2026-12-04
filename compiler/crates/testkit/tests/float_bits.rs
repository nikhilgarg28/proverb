use proverb_resolve::{PackageSource, resolve};

#[test]
fn floats_preserve_all_bits_across_backends() {
    let text = include_str!("float_bits.prvb");
    let resolved = resolve(vec![PackageSource {
        name: "float_bits".into(),
        standard: false,
        shown_under: "float_bits".into(),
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
