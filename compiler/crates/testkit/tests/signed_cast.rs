//! RFC 0172 specifies the proof result as well as the range obligation.
use proverb_testkit::litmus::report;

#[test]
fn signed_cast_preserves_the_natural_value() {
    let result = report(include_str!(
        "../../../../litmus/ops-int/signed-value.accept.prvb"
    ));
    if let Some(e) = result.all().next() {
        panic!("{}", e.rendered);
    }
}

#[test]
fn signed_cast_still_requires_both_bounds_and_proves_only_the_exact_value() {
    for source in [
        include_str!("../../../../litmus/ops-int/signed-value.reject.prvb"),
        "fn f(x: i32) -> u64 { x as u64 }",
        "fn f(x: i32) -> u8 needs(@(0 <= x)) { x as u8 }",
        "fn f(x: i32) -> u8 needs(@(x < 256)) { x as u8 }",
    ] {
        let result = report(source);
        let errors: Vec<_> = result.all().collect();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, "P0312", "{}", errors[0].rendered);
    }
}
