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
    gives(@(a === s[..mid]), @(b === s[mid..]),
          @(final!(s) === s.splice(0, mid, final!(a)).splice(mid, s.len(), final!(b))))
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

#[test]
fn restoring_a_split_uses_both_final_views_in_order() {
    let split = r#"
fn split_at_mut<T: ?Discard>(s: &mut [T], mid: usize) -> (a: &mut [T], b: &mut [T])
    needs(@(mid <= s.len()))
    gives(@(a === s[..mid]), @(b === s[mid..]),
          @(final!(s) === s.splice(0, mid, final!(a)).splice(mid, s.len(), final!(b))))
{
    (s[..mid], s[mid..])
}
"#;
    for bad in [
        split.replace("final!(a)", "final!(b)"),
        split.replace("final!(b)", "b"),
        split.replace(".splice(0, mid, final!(a))", ""),
    ] {
        let report = proverb_testkit::litmus::report(&bad);
        let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert!(codes.contains(&"P0312"), "{bad}: {codes:?}");
    }
}

#[test]
fn mutable_element_contract_proves_more_than_the_entry_value() {
    let accessor = r#"
fn at_mut<T: ?Discard>(s: &mut [T], i: usize) -> (e: &mut T)
    needs(@(i < s.len()))
    gives(@(e === s[i]), @(final!(s) === s.update(i, final!(e))))
{
    s[i]
}
"#;
    let report = proverb_testkit::litmus::report(accessor);
    assert_eq!(report.all().count(), 0);
    for bad in [
        accessor.replace("final!(e)", "e"),
        accessor.replace("s.update(i, final!(e))", "s"),
    ] {
        let report = proverb_testkit::litmus::report(&bad);
        let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert!(codes.contains(&"P0312"), "{bad}: {codes:?}");
    }
}

#[test]
fn endpoint_loans_must_exclude_the_element_from_the_remainder() {
    for (element, range, ok) in [
        ("0", "1..", true),
        ("i", "..i", true),
        ("0", "0..", false),
        ("i", "i..", false),
    ] {
        let text = format!(
            "fn parts(s: &mut [u32], i: usize) -> (&mut u32, &mut [u32])
             needs(@(0 < s.len()), @(i < s.len())) {{ (s[{element}], s[{range}]) }}"
        );
        let report = proverb_testkit::litmus::report(&text);
        let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        if ok {
            assert!(codes.is_empty(), "{text}: {codes:?}");
        } else {
            assert_eq!(codes, ["P0307"], "{text}");
        }
    }
}

#[test]
fn release_establishes_a_callers_whole_slice_guarantee() {
    let text = r#"
pub fn at_mut<T: ?Discard>(s: &mut [T], i: usize) -> (e: &mut T)
    needs(@(i < s.len()))
    gives(@(e === s[i]), @(final!(s) === s.update(i, final!(e))))
{
    s[i]
}
fn via_loan<T>(s: &mut [T], i: usize, x: T)
    needs(@(i < s.len()))
    gives(@(final!(s) === s.update(i, x)))
{
    let y = &mut at_mut(&mut s, i);
    y = x;
}
"#;
    let report = proverb_testkit::litmus::report(text);
    assert_eq!(report.all().count(), 0);
    let stale = text.replace("s.update(i, x)", "s");
    let report = proverb_testkit::litmus::report(&stale);
    assert!(report.all().any(|e| e.code == "P0312"));
}

#[test]
fn single_slice_results_keep_distinct_descriptors() {
    let text = r#"
pub fn range<T: ?Discard>(s: &[T], lo: usize, hi: usize) -> (v: &[T])
    needs(@(lo <= hi && hi <= s.len()))
    gives(@(v === s[lo..hi]))
{
    s[lo..hi]
}

pub fn range_mut<T: ?Discard>(s: &mut [T], lo: usize, hi: usize) -> (v: &mut [T])
    needs(@(lo <= hi && hi <= s.len()))
    gives(@(v === s[lo..hi]), @(final!(s) === s.splice(lo, hi, final!(v))))
{
    s[lo..hi]
}

fn main() -> u32 {
    let mut a = [9u32, 20u32, 3u32, 8u32];
    {
        let z = &range(&a[..], 4, 4);
        if z.len() != 0 {
            return 6;
        }
        let x = &range(&a[..], 1, 2);
        let y = &range(&a[..], 2, 4);
        if x.len() != 1 {
            return 1;
        }
        if y.len() != 2 {
            return 1;
        }
        if x.len() == 0 {
            return 1;
        }
        if y.len() == 0 {
            return 1;
        }
        if x[0] != 20 || y[0] != 3 {
            return 2;
        }
    }
    {
        let v = &mut range_mut(&mut a[..], 1, 3);
        if v.len() != 2 {
            return 3;
        }
        if v.len() < 2 {
            return 3;
        }
        let w = &mut range_mut(&mut v, 1, 2);
        if w.len() != 1 {
            return 4;
        }
        if w.len() == 0 {
            return 4;
        }
        w[0] = 22;
    }
    if a[0] != 9 || a[3] != 8 || a[1] != 20 || a[2] != 22 {
        return 5;
    }
    42
}
"#;
    source::compare(text, "returns 42", false);
}
