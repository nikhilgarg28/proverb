#[path = "common/source.rs"]
mod source;

#[test]
fn source_arrays_and_slices_agree_across_backends() {
    let text = r#"
fn fetch<T: Copy>(a: &[T], i: usize) -> T needs(@(i < a.len())) { a[i] }
fn maybe(a: &[u32], i: usize) -> u32 {
    if i < a.len() { fetch(&a, i) } else { 0 }
}
fn change(a: &mut [u32], i: usize) {
    if i < a.len() { a[i] = 42; }
}
fn size(a: &[u32]) -> usize { a.len() }
fn tick(n: &mut u32) -> u32 needs(@(n === 0)) gives(@(final!(n) === 1)) { n = n + 1; n }

fn main() -> u32 needs(Abort) {
    let mut n = 0u32;
    let mut a = [tick(&mut n); 4097];
    assert(n == 1);
    let empty: [u32; 0] = [];
    assert(size(&empty[..]) == 0);
    assert(maybe(&a[1..], 4294967296usize) == 0);
    let mut i = 4096usize;
    let last = &mut a[i..];
    i = 0;
    change(&mut last, i);
    assert(0usize < last.len());
    last[0]
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn adjacent_mutable_results_update_the_original_subslice() {
    let text = r#"
fn split_at_mut<T: ?Discard>(s: &mut [T], mid: usize) -> (a: &mut [T], b: &mut [T])
    needs(@(mid <= s.len()))
    gives(@(a === s[..mid]), @(b === s[mid..]))
{
    (s[..mid], s[mid..])
}

fn paint(s: &mut [u32], mid: usize) -> bool {
    let n = s.len();
    if mid > n { return false; }
    let (left, right) = &mut split_at_mut(&mut s, mid);
    if left.len() > 0 { left[0] = 20; }
    if right.len() > 0 { right[0] = 22; }
    left.len() == mid && right.len() == n - mid
}

fn main() -> u32 {
    let mut a = [1u32, 2u32, 3u32, 4u32];
    if !paint(&mut a[1..3], 0) { return 8; }
    if a[1] != 22 { return 1; }
    if !paint(&mut a[1..3], 2) { return 8; }
    if a[1] != 20 { return 2; }
    if a[2] != 3 { return 3; }
    if !paint(&mut a[1..3], 1) { return 8; }
    if a[1] != 20 { return 4; }
    if a[2] != 22 { return 5; }
    if !paint(&mut a[2..2], 0) { return 8; }
    if a[0] != 1 { return 6; }
    if a[3] != 4 { return 7; }
    42
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn exclusive_range_results_require_a_common_cut_on_the_same_parent() {
    use proverb_testkit::litmus;

    for (places, expected) in [
        ("(s[mid..], s[..mid])", None),
        ("(s[..mid], s[..])", Some("P0307")),
        ("(s[..mid], s[..mid])", Some("P0307")),
        ("(s[..], s[mid..])", Some("P0307")),
    ] {
        let text = format!(
            "fn parts(s: &mut [u32], mid: usize) -> (&mut [u32], &mut [u32])
             needs(@(mid <= s.len())) {{ {places} }}"
        );
        let report = litmus::report(&text);
        let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert_eq!(errors, expected.into_iter().collect::<Vec<_>>(), "{text}");
    }
}

#[test]
fn splitting_keeps_the_parent_held_and_still_requires_bounds() {
    use proverb_testkit::litmus;

    let split = r#"
fn parts(s: &mut [u32], mid: usize) -> (&mut [u32], &mut [u32])
    needs(@(mid <= s.len()))
{
    (s[..mid], s[mid..])
}
"#;
    let early = r#"
fn early(s: &mut [u32]) -> usize {
    let (a, b) = &mut parts(&mut s, 0);
    let n = s.len();
    if a.len() == 0 { b.len() } else { n }
}
"#;
    for (text, expected) in [
        (format!("{split}{early}"), "P0307"),
        (split.replace("needs(@(mid <= s.len()))", ""), "P0312"),
    ] {
        let report = litmus::report(&text);
        let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert_eq!(errors, [expected], "{text}");
    }
}

#[test]
fn logical_ranges_require_both_bounds_even_for_reflexivity() {
    use proverb_testkit::litmus;

    for premise in ["lo <= hi && hi <= s.len()", "lo <= hi", "hi <= s.len()"] {
        let text = format!(
            "fn bounds(s: &[u32], lo: usize, hi: usize) -> (x: bool)
             needs(@({premise}))
             gives(@(s[lo..hi] === s[lo..hi])) {{ true }}"
        );
        let report = litmus::report(&text);
        let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        if premise.contains("&&") {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(errors.contains(&"P0312"), "{text}: {errors:?}");
        }
    }
}

#[test]
fn exchanged_slice_models_are_rejected() {
    let report = proverb_testkit::litmus::report(
        r#"
fn wrong<T: ?Discard>(s: &[T], mid: usize) -> (a: &[T], b: &[T])
    needs(@(mid <= s.len()))
    gives(@(a === s[mid..]), @(b === s[..mid]))
{
    (s[..mid], s[mid..])
}
"#,
    );
    assert!(report.all().any(|e| e.code == "P0312"));
}
