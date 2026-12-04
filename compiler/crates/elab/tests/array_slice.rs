use proverb_resolve::{PackageSource, resolve};
use proverb_syntax::Source;

#[test]
fn index_and_range_need_bounds_proofs() {
    for (source, access) in [
        ("fn f(a: &[u32], i: usize) -> u32 { a[i] }", "a[i]"),
        (
            "fn f() -> u32 { let a = [10u32, 20]; a[4294967296] }",
            "a[4294967296]",
        ),
        (
            "fn size(a: &[u32]) -> usize { a.len() } fn f(a: &[u32], i: usize) -> usize { size(&a[..i]) }",
            "a[..i]",
        ),
    ] {
        let resolved = resolve(vec![PackageSource {
            name: "arrays".into(),
            standard: false,
            shown_under: "arrays".into(),
            files: vec![("main.prvb".into(), source.into())],
        }]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let result = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(result.diags.is_empty(), "{}", result.render(&resolved));
        let (_, diagnostic) = proverb_elab::check_core(&resolved, &result).expect(source);
        assert_eq!(diagnostic.code, proverb_elab::codes::PROOF_NOT_FOUND);
        let rendered = proverb_syntax::render_text(&Source::new("main.prvb", source), &diagnostic);
        assert!(
            rendered.contains(&format!("cannot prove that `{access}` is in bounds")),
            "{rendered}"
        );
        assert!(
            rendered.contains("a bounds proof is needed here"),
            "{rendered}"
        );
    }
}

#[test]
fn a_bounds_failure_does_not_label_other_accesses() {
    let source = "fn f(a: &[u32], i: usize) -> u32 needs(@(i < a.len())) { let x = a[i]; let y = a[0]; x + y }";
    let resolved = resolve(vec![PackageSource {
        name: "array".into(),
        standard: false,
        shown_under: "array".into(),
        files: vec![("main.prvb".into(), source.into())],
    }]);
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let result = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(result.diags.is_empty(), "{}", result.render(&resolved));
    let (_, diagnostic) = proverb_elab::check_core(&resolved, &result).unwrap();
    assert_eq!(diagnostic.code, proverb_elab::codes::PROOF_NOT_FOUND);
    let rendered = proverb_syntax::render_text(&Source::new("main.prvb", source), &diagnostic);
    assert!(rendered.contains("a bounds proof is missing in this function"));
    assert!(!rendered.contains("this access requires a proof"));
}
