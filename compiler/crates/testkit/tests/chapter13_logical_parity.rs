//! Phase C regressions for the Chapter 13 migration: logical, charter
//! and permission behavior of the frozen legacy sources (ledger
//! M1-300..399). Each test pairs the recovered behavior with a nearby
//! program that must still reject.
use proverb_testkit::litmus;

fn accepts(source: &str) {
    if let Some(e) = litmus::report(source).all().next() {
        panic!("{source}\n{}", e.rendered);
    }
}

fn rejects(source: &str, code: &str) {
    let report = litmus::report(source);
    let errors: Vec<_> = report.all().collect();
    assert_eq!(errors.len(), 1, "{source}");
    assert_eq!(errors[0].code, code, "{}", errors[0].rendered);
}

/// M1-300 (8f0d87): a proof hole after a logical `let` sees the value
/// bound, as Core's context does (`core.ctx`), not only its type.
#[test]
fn a_hole_after_a_logical_let_knows_the_value() {
    accepts("logic fn law() -> @(0 === 0) { let zero: Nat = 0; let proof: @(zero === 0) = _; _ }");
    accepts("logic fn law(n: Nat) -> @(n === n) { let m: Nat = n; let p: @(m === n) = _; _ }");
    accepts(
        "logic fn law() -> @(true === true) { let t: bool = true; let p: @(t === true) = _; _ }",
    );
    // The value is the one bound: another value proves nothing.
    rejects(
        "logic fn law() -> @(0 === 0) { let one: Nat = 1; let proof: @(one === 0) = _; _ }",
        "P0312",
    );
    rejects(
        "logic fn law(n: Nat, k: Nat) -> @(n === n) { let m: Nat = k; let p: @(m === n) = _; _ }",
        "P0312",
    );
}
