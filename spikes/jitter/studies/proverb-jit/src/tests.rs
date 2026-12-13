use super::*;
const V1: &str = include_str!("../samples/v1.prvb");
const V2: &str = include_str!("../samples/v2.prvb");

#[test]
fn cold_warm_edit_revert() {
    let mut s = Session::default();
    let cold = s.run(V1, &[]).unwrap();
    assert_eq!(cold.value, 41);
    assert_eq!(cold.stats.compiled, ["main", "choose", "double"]);
    assert_eq!(cold.stats.misses, 2);
    let warm = s.run(V1, &[]).unwrap();
    assert_eq!(warm.value, 41);
    assert!(warm.hit && warm.stats.compiled.is_empty() && warm.stats.misses == 0);
    let edit = s.run(V2, &[]).unwrap();
    assert_eq!(edit.value, 61);
    assert_eq!(edit.proof_counts, Some((3, 1)));
    assert_eq!(edit.stats.compiled, ["double"]);
    assert_eq!(edit.stats.stubs, 0);
    let back = s.run(V1, &[]).unwrap();
    assert_eq!(back.value, 41);
    assert!(back.hit && back.stats.compiled.is_empty());
    let other = s.run(&V1.replace("choose(20)", "choose(0)"), &[]).unwrap();
    assert_eq!(other.value, 99);
    assert_eq!(other.stats.compiled, ["main", "cold"]);
}
#[test]
fn priority_without_execution() {
    let mut s = Session::default();
    let report = s.run(V1, &["cold".into(), "choose".into()]).unwrap();
    assert_eq!(report.stats.compiled, ["cold", "choose", "main", "double"]);
    assert_eq!(report.stats.misses, 1);
    assert_eq!(report.value, 41);
}
#[test]
fn invalid_proof_never_executes() {
    let mut s = Session::default();
    let src = include_str!("../samples/proof.prvb");
    assert_eq!(s.run(src, &[]).unwrap().value, 42);
    let error = s
        .run(include_str!("../samples/bad.prvb"), &[])
        .err()
        .unwrap();
    assert!(error.contains("P0312"), "{error}");
    assert_eq!(s.images.len(), 1);
    assert!(s.run(src, &[]).unwrap().stats.compiled.is_empty());
}
#[test]
fn changed_abi_rebuilds() {
    let mut s = Session::default();
    s.run(V1, &[]).unwrap();
    let edit = V1
        .replace("fn double(x: u32)", "fn double(x: u32, y: u32)")
        .replace("x * 2", "x * y")
        .replace("double(x)", "double(x, 4)");
    let r = s.run(&edit, &[]).unwrap();
    assert!(r.new_engine);
    assert_eq!(r.value, 81);
}
#[test]
fn real_examples() {
    let mut s = Session::default();
    for (src, expected) in [
        (include_str!("../samples/fibonacci.prvb"), 144),
        (include_str!("../samples/ackermann.prvb"), 125),
        (include_str!("../samples/collatz.prvb"), 3142),
        (include_str!("../samples/unit.prvb"), 0),
        (include_str!("../samples/max.prvb"), 42),
    ] {
        let cold = s.run(src, &[]).unwrap();
        assert_eq!(cold.value, expected);
        let hot = s.run(src, &[]).unwrap();
        assert_eq!(hot.value, expected);
        assert!(hot.stats.compiled.is_empty());
        assert_eq!(hot.stats.misses, 0);
    }
}

#[test]
fn whitespace_changes_text_but_reuses_runtime_bodies() {
    let mut s = Session::default();
    s.run(V1, &[]).unwrap();
    let r = s.run(&format!("\n{V1}"), &[]).unwrap();
    assert!(!r.hit);
    assert!(r.stats.compiled.is_empty());
    assert_eq!(r.value, 41);
}
