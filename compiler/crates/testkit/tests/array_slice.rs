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
fn tick(n: &mut u32) -> u32 needs(@(n === 0)) gives(@(final!(n) === 1)) { *n = *n + 1; *n }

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
    change(last, i);
    assert(0usize < last.len());
    last[0]
}
"#;
    source::compare(text, "returns 42", false);
}

/// Every range of up to nine elements, reversed and rotated by every number of
/// places: std swaps two halves from opposite ends, so an odd length keeps its
/// middle element, and the elements after the range stay.
#[test]
fn reversing_and_rotating_a_range_moves_each_element() {
    let text = r#"
fn fresh() -> (xs: [u32; 9]) { [1u32, 2, 3, 4, 5, 6, 7, 8, 9] }
fn reversed(n: usize) -> bool needs(@(n <= 9)) {
    let mut xs = fresh();
    let ys = fresh();
    { let s = &mut xs[0..n]; s.reverse(); }
    let mut i = 0usize;
    while i < 9 {
        if i < n { if xs[i] != ys[n - 1 - i] { return false; } } else { if xs[i] != ys[i] { return false; } }
        i = i + 1;
    }
    true
}
fn rotated(n: usize, k: usize, left: bool) -> bool needs(@(n <= 9), @(k <= n)) {
    let mut xs = fresh();
    let ys = fresh();
    { let s = &mut xs[0..n]; if left { s.rotate_left(k); } else { s.rotate_right(k); } }
    let mut i = 0usize;
    while i < 9 {
        if i < n {
            let mut from = if left { i + k } else { i + (n - k) };
            if n <= from { from = from - n; }
            if n <= from { return false; }
            if xs[i] != ys[from] { return false; }
        } else { if xs[i] != ys[i] { return false; } }
        i = i + 1;
    }
    true
}
fn main() -> u32 {
    let mut n = 0usize;
    while n <= 9 {
        if !reversed(n) { return 1; }
        let mut k = 0usize;
        while k <= n {
            if !rotated(n, k, true) { return 2; }
            if !rotated(n, k, false) { return 3; }
            k = k + 1;
        }
        n = n + 1;
    }
    42
}
"#;
    source::compare(text, "returns 42", false);
}

/// A slice's length is a `usize`, stored in full. Elements without bytes make
/// a slice of more than 2^32 of them without the memory.
#[test]
fn slices_of_more_than_four_billion_elements_keep_their_length() {
    let text = r#"
struct Both { first: usize, second: usize }
fn size(a: &[()]) -> usize { a.len() }
fn rest(a: &[()], from: usize) -> usize { if from <= a.len() { size(&a[from..]) } else { 0 } }
fn borrowed(a: &mut [()]) -> usize { size(&a) }
fn both(a: &[()], b: &[()]) -> Both { Both { first: a.len(), second: b.len() } }
fn tail(a: &[()], from: usize) -> &[()] needs(@(from <= a.len())) { &a[from..] }
fn last(a: &[()], from: usize) -> usize { if from <= a.len() { size(&tail(&a, from)) } else { 0 } }

fn main() -> u32 {
    let mut a = [(); 4294967301];
    if size(&a[..]) != 4294967301 { return 1; }
    if size(&a[5..]) != 4294967296 { return 2; }
    if size(&a[..4294967295]) != 4294967295 { return 3; }
    if rest(&a[..], 4294967299) != 2 { return 4; }
    if borrowed(&mut a[..]) != 4294967301 { return 5; }
    let pair = both(&a[1..], &a[2..4294967300]);
    if pair.first != 4294967300 { return 6; }
    if pair.second != 4294967298 { return 7; }
    let all = [(); 18446744073709551615];
    if size(&all[1..]) != 18446744073709551614 { return 8; }
    if last(&a[..], 3) != 4294967298 { return 9; }
    42
}
"#;
    source::compare(text, "returns 42", false);
}

/// One implementation for every array length: the evidence a call carries
/// names the length, through arrays of arrays, a caller's own length and an
/// associated type that is an array of it (`core.check.evidence`).
#[test]
fn an_implementation_for_arrays_runs_at_each_length() {
    let text = r#"
trait Size { type Out: Copy; fn count(&self) -> usize; fn same(self) -> Self::Out; }
impl Size for u32 { type Out = u32; fn count(&self) -> usize { 1 } fn same(self) -> u32 { self } }
impl<T: Copy, const N: usize> Size for [T; N] {
    type Out = [T; N];
    fn count(&self) -> usize { self.len() }
    fn same(self) -> [T; N] { self }
}
fn through<S: Size + Copy>(s: S) -> S::Out { s.same() }
fn total<S: Size>(s: &S) -> usize { s.count() }
fn outer<T: Copy, const M: usize>(xs: &[T; M]) -> usize { total(&xs) }
fn main() -> u32 {
    let a = [[1u32, 2, 3], [4, 5, 6]];
    let b: [[u32; 3]; 2] = through(a);
    let c = [1u8, 2, 3, 4]; let d: [u32; 5] = through([7u32; 5]);
    if total(&a) == 2 && total(&b[1]) == 3 && outer(&a) == 2 && outer(&c) == 4 && total(&d) == 5 { 42 } else { 1 }
}
"#;
    source::compare(text, "returns 42", false);
}

/// The trait's default runs at an array and calls the implementation's own
/// member, which calls the elements' by their evidence.
#[test]
fn a_default_member_runs_at_arrays_of_arrays() {
    let text = r#"
trait Tag { fn tag(&self) -> u32; fn twice(&self) -> u32 { self.tag().wrapping_add(self.tag()) } }
impl Tag for u8 { fn tag(&self) -> u32 { 3 } }
impl<T: Tag + Copy, const N: usize> Tag for [T; N] {
    fn tag(&self) -> u32 { let mut s = 0u32; for i in 0..self.len() { s = s.wrapping_add(self[i].tag()); } s }
}
fn at<T: Tag>(x: &T) -> u32 { x.twice() }
fn main() -> u32 { let a = [[1u8, 2], [3, 4], [5, 6]]; if at(&a) == 36 && at(&a[0]) == 12 { 42 } else { at(&a) } }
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
    (&mut s[..mid], &mut s[mid..])
}

fn paint(s: &mut [u32], mid: usize) -> bool {
    let n = s.len();
    if mid > n { return false; }
    let (left, right) = split_at_mut(s, mid);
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
        ("(&mut s[mid..], &mut s[..mid])", None),
        ("(&mut s[..mid], &mut s[..])", Some("P0307")),
        ("(&mut s[..mid], &mut s[..mid])", Some("P0307")),
        ("(&mut s[..], &mut s[mid..])", Some("P0307")),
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
    (&mut s[..mid], &mut s[mid..])
}
"#;
    let early = r#"
fn early(s: &mut [u32]) -> usize {
    let (a, b) = parts(s, 0);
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
    (&s[..mid], &s[mid..])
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
    (&mut s[..mid], &mut s[mid..])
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
    &mut s[i]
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
             needs(@(0 < s.len()), @(i < s.len())) {{ (&mut s[{element}], &mut s[{range}]) }}"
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
    &mut s[i]
}
fn via_loan<T>(s: &mut [T], i: usize, x: T)
    needs(@(i < s.len()))
    gives(@(final!(s) === s.update(i, x)))
{
    let y = &mut *at_mut(s, i);
    *y = x;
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
    &s[lo..hi]
}

pub fn range_mut<T: ?Discard>(s: &mut [T], lo: usize, hi: usize) -> (v: &mut [T])
    needs(@(lo <= hi && hi <= s.len()))
    gives(@(v === s[lo..hi]), @(final!(s) === s.splice(lo, hi, final!(v))))
{
    &mut s[lo..hi]
}

fn main() -> u32 {
    let mut a = [9u32, 20u32, 3u32, 8u32];
    {
        let z = &*range(&a[..], 4, 4);
        if z.len() != 0 {
            return 6;
        }
        let x = &*range(&a[..], 1, 2);
        let y = &*range(&a[..], 2, 4);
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
        let v = &mut *range_mut(&mut a[..], 1, 3);
        if v.len() != 2 {
            return 3;
        }
        if v.len() < 2 {
            return 3;
        }
        let w = &mut *range_mut(v, 1, 2);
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

#[test]
fn quantified_scan_bound_is_checked_on_entry_and_after_each_step() {
    let walk = r#"
fn walk(s: &[u32]) -> (end: usize)
    gives(@(end === s.len()), @(forall |j: Nat| j < end ==> j < s.len()))
{
    let mut i = 0usize;
    let mut le: @(i <= s.len()) = _;
    let mut bounded: @(forall |j: Nat| j < i ==> j < s.len()) = |_j, _h| _;
    while i < s.len() {
        i += 1;
        le = _;
        bounded = |_j, _h| _;
    }
    i
}
"#;
    let report = proverb_testkit::litmus::report(walk);
    assert_eq!(report.all().count(), 0);

    // Initially zero is a lower bound for every index. One is not.
    let changed = r#"
fn step(n: usize) {
    let mut i = 0usize;
    let mut ok: @(forall |j: Nat| j < n ==> i <= j) = |_j, _h| _;
    i = 1;
    ok = |_j, _h| _;
}
"#;
    for bad in [changed.to_owned(), changed.replace("0usize", "1usize")] {
        let report = proverb_testkit::litmus::report(&bad);
        assert!(report.all().any(|e| e.code == "P0312"));
    }
}

#[test]
fn indexed_proofs_keep_the_bounds_inside_the_quantifier() {
    let law = r#"
fn law(s: &[u32]) {
    let proof: @(forall |j: Nat| j < s.len() ==> s[j] === s[j]) = |_j, _bound| _;
}
"#;
    let report = proverb_testkit::litmus::report(law);
    assert_eq!(report.all().count(), 0);
    for bad in [
        law.replace("j < s.len()", "j <= s.len()"),
        law.replace("=== s[j]", "=== s[j + 1]"),
        law.replace("=== s[j]", "=== 7"),
    ] {
        let report = proverb_testkit::litmus::report(&bad);
        let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert!(codes.contains(&"P0312"), "{bad}: {codes:?}");
    }
}

#[test]
fn indexed_proofs_survive_the_loop_head() {
    let walk = r#"
fn walk(s: &[u32]) -> (end: usize)
    gives(@(end === s.len()), @(forall |j: Nat| j < s.len() ==> s[j] === s[j]))
{
    let mut i = 0usize;
    let mut le: @(i <= s.len()) = _;
    let mut bounded: @(forall |j: Nat| j < s.len() ==> s[j] === s[j]) = |_j, _h| _;
    while i < s.len() {
        i += 1;
        le = _;
        bounded = |_j, _h| _;
    }
    i
}
"#;
    let report = proverb_testkit::litmus::report(walk);
    assert_eq!(report.all().count(), 0);
    let two = r#"
fn law(s: &[u32]) {
    let p: @(forall |j: Nat, k: Nat| j < s.len() ==> k < s.len() ==>
        s[j] === s[j] && s[k] === s[k]) = |_j, _k, _a, _b| _;
}
"#;
    let report = proverb_testkit::litmus::report(two);
    assert_eq!(report.all().count(), 0);
    let bad = two.replace("s[k] === s[k]", "s[k] === s[j]");
    let report = proverb_testkit::litmus::report(&bad);
    assert!(report.all().any(|e| e.code == "P0312"));
}

#[test]
fn raw_writes_do_not_supply_read_proofs() {
    use proverb_testkit::litmus;
    let write = r#"
fn write(s: &mut [u32], i: usize, j: usize, value: u32)
    needs(@(j < s.len()), @(i < s.len()), @(j < i))
{
    let saved = s[j];
    s[i] = value;
    let _length: @(j < s.len()) = _;
}
"#;
    assert_eq!(litmus::report(write).all().count(), 0);
    for claim in ["s[i] === value", "s[j] === saved"] {
        let bare = write.replace("_length: @(j < s.len())", &format!("_read: @({claim})"));
        assert!(
            litmus::report(&bare).all().any(|e| e.code == "P0312"),
            "{bare}"
        );
    }
}

#[test]
fn accessor_release_evidence_is_checked_at_the_future_snapshot() {
    use proverb_testkit::litmus;
    let good = r#"
logic fn refl<X: Logical + Copy>(x: X) -> @(x === x) { _ }
fn pass<T>(s: &mut T) -> (r: &mut T)
    gives(@(snap!(final!(s)) === snap!(final!(r))))
{
    s # (|x: Snap<T>| refl(x))
}
"#;
    assert_eq!(litmus::report(good).all().count(), 0);
    // Both original and future values have the right carrier. Ignoring
    // the proof or applying it at entry would accept this stale proof.
    let stale = good
        .replace("s #", "let initial: Snap<T> = snap!(s); s #")
        .replace("refl(x)", "refl(initial)");
    assert!(litmus::report(&stale).all().any(|e| e.code == "P0312"));
    let wrong = good.replace("|x: Snap<T>|", "|x: Nat|");
    assert!(litmus::report(&wrong).all().count() > 0);
}

#[test]
fn release_proof_uses_mutable_components_in_result_order() {
    use proverb_testkit::litmus;
    let pair = r#"
logic fn refl<X: Logical + Copy>(x: X) -> @(x === x) { _ }
fn pair<T>(s: &mut T, t: &mut T) -> (a: &mut T, b: &mut T)
    gives(@(snap!(final!(s)) === snap!(final!(a))), @(snap!(final!(t)) === snap!(final!(b))))
{
    (s, t) # (|x: Snap<T>, _y: Snap<T>| refl(x), |_x: Snap<T>, y: Snap<T>| refl(y))
}
"#;
    assert_eq!(litmus::report(pair).all().count(), 0);
    let crossed = pair.replace(
        "_x: Snap<T>, y: Snap<T>| refl(y)",
        "x: Snap<T>, _y: Snap<T>| refl(x)",
    );
    assert!(litmus::report(&crossed).all().any(|e| e.code == "P0312"));
    let short = pair.replace(", _y: Snap<T>", "");
    assert!(litmus::report(&short).all().count() > 0);
}

#[test]
fn explicit_model_application_uses_the_runtime_type_model() {
    use proverb_testkit::litmus;
    let source = r#"
use std::logical::Model;
logic fn refl<X: Logical + Copy>(x: X) -> @(x === x) { _ }
fn pass<T: Model>(s: &mut T) -> (r: &mut T)
    gives(@(final!(s) === final!(r)))
{
    s # (|x: Snap<T>| refl(T::model(x)))
}
"#;
    assert_eq!(litmus::report(source).all().count(), 0);
    let wrong = source.replace("refl(T::model(x))", "refl(x)");
    assert!(litmus::report(&wrong).all().any(|e| e.code == "P0312"));
}

#[test]
fn later_guarantees_can_pass_earlier_bounds_as_proofs() {
    use proverb_testkit::litmus;
    let source = r#"
logic fn observe(i: Nat, h: @(i < 1)) -> Nat { i }
fn zero() -> (v: usize)
    gives(b: @(v < 1), @(observe(v, b) === observe(v, b)))
{
    0
}
"#;
    let report = litmus::report(source);
    assert_eq!(report.all().count(), 0);
    let out_of_bounds = source.replace("    0", "    1");
    let report = litmus::report(&out_of_bounds);
    assert!(report.all().any(|error| error.code == "P0312"));
    let invalid = source.replace("    0", "    let leaked = b; 0");
    let report = litmus::report(&invalid);
    assert!(report.all().any(|error| error.code == "P0100"));
}

#[test]
fn accessor_return_uses_the_written_proof_and_keeps_the_place() {
    use proverb_testkit::litmus;
    let source = r#"
fn share(n: &u32) -> (r: &u32)
    needs(h: @(n > 0), weak: @(n < 100))
    gives(g: @(r > 0))
{
    n # {g: h}
}
"#;
    assert_eq!(litmus::report(source).all().count(), 0);
    // The correct proof is still in scope. Ignoring the explicit
    // evidence and solving a fresh hole would incorrectly accept this.
    let wrong = source.replace("{g: h}", "{g: weak}");
    assert!(litmus::report(&wrong).all().any(|e| e.code == "P0312"));
}

#[test]
fn restated_accessor_passes_the_loan_and_final_result_through_the_trait() {
    use proverb_testkit::litmus;
    let source = r#"
trait Gate {
    logic fn permits(n: Nat) -> Prop;
    fn borrow(&self, x: &mut u32) -> (r: &mut u32)
        needs(@(Self::permits(x)))
        gives(@(r === x), @(final!(r) === final!(x)));
}
struct Permit {}
impl Gate for Permit {
    logic fn permits(n: Nat) -> Prop { n > 0 }
    fn borrow(&self, x: &mut u32) -> (cell: &mut u32)
        needs(@(x > 0))
        gives(@(cell === x), @(final!(cell) === final!(x))) { x }
}
fn forward<G: Gate>(g: &G, x: &mut u32) -> (r: &mut u32)
    needs(@(G::permits(x)))
    gives(@(r === x), @(final!(r) === final!(x))) { g.borrow(x) }
"#;
    assert_eq!(litmus::report(source).all().count(), 0);
    let stale = source.replace("final!(cell) === final!(x)", "final!(cell) === x");
    assert!(litmus::report(&stale).all().any(|e| e.code == "P0200"));
}

#[test]
fn dependent_quantifier_types_the_proof_before_its_use() {
    use proverb_testkit::litmus;
    let source = r#"
logic fn observe(i: Nat, h: @(i < 1)) -> Nat { i }
logic fn reflexive(i: Nat) -> @(forall |h: @(i < 1)| observe(i, h) === observe(i, h)) {
    |_h| _
}
"#;
    assert_eq!(litmus::report(source).all().count(), 0);
    let unused = "logic fn unused(p: Prop) -> Prop { forall |h: @p| p }";
    assert!(litmus::report(unused).all().any(|e| e.code == "P0300"));
}

#[test]
fn const_array_members_specialize_per_receiver_length() {
    let text = r#"
trait Size {
    fn size(&self) -> usize;
}
impl<T, const N: usize> Size for [T; N] {
    fn size(&self) -> usize { self.len() }
}
fn main() -> u32 {
    let e: [u32; 0] = [];
    let a = [0u32; 42];
    if <[u32; 0] as Size>::size(&e) == 0 && <[u32; 42] as Size>::size(&a) == 42 { 42 } else { 0 }
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn array_members_yield_shared_and_mutable_full_views() {
    let text = r#"
trait View<T> {
    fn view(&self) -> &[T];
    fn view_mut(&mut self) -> &mut [T];
}
impl<T, const N: usize> View<T> for [T; N] {
    fn view(&self) -> &[T] { &self[..] }
    fn view_mut(&mut self) -> &mut [T] { &mut self[..] }
}
fn main() -> u32 needs(Abort) {
    let mut a = [0u32, 2u32];
    {
        let v = &mut *<[u32; 2] as View<u32>>::view_mut(&mut a);
        assert(v.len() == 2);
        v[1] = 42;
    }
    let w = &*<[u32; 2] as View<u32>>::view(&a);
    assert(w.len() == 2);
    w[1]
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn const_array_trait_keeps_type_arguments_separate_from_length() {
    let text = r#"
trait Pick<T> {
    fn pick(&self, value: T) -> (r: T) gives(@(r === value));
}
impl<T, const N: usize> Pick<T> for [T; N] {
    fn pick(&self, value: T) -> (r: T) gives(@(r === value)) { value }
}
fn main() -> u32 {
    let a: [u32; 0] = [];
    let b = [0u32, 1u32];
    let n = <[u32; 0] as Pick<u32>>::pick(&a, 42);
    <[u32; 2] as Pick<u32>>::pick(&b, n)
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn const_lengths_reach_arrays_inside_other_types() {
    // `relay` has a length of its own, also called `N`
    let text = r#"
struct Wrap<T> { v: T }
fn some<const N: usize>(a: [u32; N]) -> Option<[u32; N]> { Some(a) }
fn wrap<const N: usize>(a: [u32; N]) -> Wrap<[u32; N]> { Wrap { v: a } }
fn nest<const N: usize>(a: [u32; N]) -> Option<(bool, Option<[u32; N]>)> {
    Some((true, Some(a)))
}
fn both<const N: usize, const M: usize>(a: [u32; N], b: [u8; M]) -> (Option<[u8; M]>, [u32; N]) {
    (Some(b), a)
}
fn flag<const N: usize>(a: &(bool, [u32; N])) -> bool { a.0 }
fn none<const N: usize>() -> Option<[u32; N]> { None }
fn relay<const M: usize, const N: usize>(a: [u32; M], b: [u8; N]) -> Option<[u32; M]> {
    let _b = b;
    some<M>(a)
}
fn last(x: Option<[u32; 3]>) -> u32 { match x { Some(a) => a[2], None => 0 } }
fn main() -> u32 {
    let a = [1u32, 2u32, 7u32];
    let nested = match nest<3>(a) { Some((_, Some(b))) => b[2], _ => 0 };
    let empty = last(none<3>());
    let pair = (true, a);
    let w = wrap<3>(a);
    let halves = both<3, 2>(a, [1u8, 2u8]);
    let ok = last(some<3>(a)) == 7 && w.v[2] == 7 && nested == 7
        && halves.1[2] == 7 && flag<3>(&pair) && empty == 0
        && last(relay<3, 2>(a, [1u8, 2u8])) == 7;
    if ok { 42 } else { 0 }
}
"#;
    source::compare(text, "returns 42", false);
    // the length is the call's, not the caller's `N`
    let report = proverb_testkit::litmus::report(
        r#"
fn some<const N: usize>(a: [u32; N]) -> Option<[u32; N]> { Some(a) }
fn bad<const N: usize>(b: [u8; N]) -> u32 {
    let _b = b;
    match some<3>([1u32, 2u32, 3u32]) { Some(a) => a[4], None => 0 }
}
"#,
    );
    assert!(report.all().any(|e| e.code == "P0312"));
}

#[test]
fn const_array_parameters_are_rigid_and_overlap_fixed_heads() {
    for (text, code) in [
        (
            r#"fn bad<T, const N:usize, const M:usize>(a: &[T;N]) -> &[T;M] { a }"#,
            "P0200",
        ),
        (
            r#"
trait Code { fn value(&self) -> u32; }
impl<T, const N: usize> Code for [T; N] { fn value(&self) -> u32 { 1 } }
impl<T> Code for [T; 2] { fn value(&self) -> u32 { 2 } }
"#,
            "P0235",
        ),
        (
            r#"
trait Read { type Element; fn read(&self, i: usize) -> &Self::Element; }
impl<T, const N: usize> Read for [T; N] {
 type Element = T;
 fn read(&self, i: usize) -> &Self::Element { &self[i] }
}
"#,
            "P0312",
        ),
    ] {
        let report = proverb_testkit::litmus::report(text);
        assert!(
            report.all().any(|e| e.code == code),
            "{text} should fail with {code}"
        );
    }
}

#[test]
fn accessor_bounds_use_a_concrete_abi_for_place_results() {
    let text = r#"
trait Cell {
    fn cell(&self) -> &u32;
    fn cell_mut(&mut self) -> &mut u32;
}
struct Cells { data: [u32; 1] }
impl Cell for Cells {
    fn cell(&self) -> &u32 { &self.data[0] }
    fn cell_mut(&mut self) -> &mut u32 { &mut self.data[0] }
}
fn shared<T: Cell>(x: &T) -> &u32 { x.cell() }
fn exclusive<T: Cell>(x: &mut T) -> &mut u32 { x.cell_mut() }
fn main() -> u32 {
    let mut a = Cells { data: [0u32] };
    *exclusive(&mut a) = 42;
    *shared(&a)
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn index_loan_keeps_the_entry_index() {
    source::compare(
        r#"
fn main() -> u32 {
    let mut a = [0u32, 1u32];
    let mut i = 0usize;
    {
        let x = &mut a[i];
        i = 1;
        *x = 42;
    }
    a[0]
}
"#,
        "returns 42",
        false,
    );
}

#[test]
fn bracket_proof_checks_the_borrowed_index() {
    let accessors = r#"
fn shared<T: ?Discard>(s: &[T], i: usize) -> &T
    needs(h: @(i < s.len())) { &(s[i] by h) }
fn writable<T: ?Discard>(s: &mut [T], i: usize) -> &mut T
    needs(h: @(i < s.len())) { &mut (s[i] by h) }
"#;
    let report = proverb_testkit::litmus::report(accessors);
    assert_eq!(report.all().count(), 0);
    let wrong = accessors.replace("i < s.len()", "0 < s.len()");
    let report = proverb_testkit::litmus::report(&wrong);
    assert!(report.all().any(|e| e.code == "P0312"));
}

#[test]
fn distinct_indices_prove_separation_and_restore_both_elements() {
    let program = r#"
fn two<T: ?Discard>(s: &mut [T], i: usize, j: usize) -> (a: &mut T, b: &mut T)
    needs(@(i < s.len()), @(j < s.len()), @(!(i === j)))
    gives(@(a === s[i]), @(b === s[j]),
        @(final!(s) === s.update(i, final!(a)).update(j, final!(b))))
{
    (&mut s[i], &mut s[j])
}
fn main() -> u32 {
    let mut a = [0u32, 1u32];
    {
        let s = &mut a[..];
        if 1usize < s.len() {
            let (x, y) = two(s, 0, 1);
            *x = 41;
            *y = 42;
        }
    }
    if a[0] != 41 { return 0; }
    a[1]
}
"#;
    source::compare(program, "returns 42", false);
    let accessor = program.split("fn main").next().unwrap();
    for (bad, expected) in [
        (accessor.replace(", @(!(i === j))", ""), "P0307"),
        (accessor.replace("!(i === j)", "!(i === 0)"), "P0307"),
        (
            accessor.replace("(&mut s[i], &mut s[j])", "(&mut s[i], &mut s[i])"),
            "P0307",
        ),
        (accessor.replace("final!(b)", "final!(a)"), "P0312"),
    ] {
        let report = proverb_testkit::litmus::report(&bad);
        let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert!(codes.contains(&expected), "{bad}: {codes:?}");
    }
}

#[test]
fn splice_replacements_check_their_own_range_bounds() {
    use proverb_testkit::litmus;
    let source = r#"
fn prefix<T: ?Discard>(s: &[T], i: usize)
    needs(@(i <= s.len()))
    gives(@(s.splice(0, i, s[..i]) === s.splice(0, i, s[0..i])))
{}
"#;
    for source in [source.to_owned(), source.replace("&[T]", "&[T; 4]")] {
        assert_eq!(litmus::report(&source).all().count(), 0);
        // Even two identical replacements need in-bounds source ranges.
        let bad = source.replace("..i]", "..i + 1]");
        assert!(litmus::report(&bad).all().any(|e| e.code == "P0312"));
    }
}

#[test]
fn reading_an_array_after_moving_a_record_out_of_a_slice() {
    // Searching for the bounds of the second read also sees the equation
    // for the old record. Reducing its fields used to overflow the stack.
    let source = r#"
use std::mem::replace;
struct Parcel { value: u32 }
fn check() -> bool {
    let mut a = [Parcel { value: 1 }, Parcel { value: 2 }];
    let old = replace(&mut a[..][1], Parcel { value: 39 });
    old.value == 2 && a[0].value == 1 && a[1].value == 39
}
"#;
    let report = proverb_testkit::litmus::report(source);
    let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn symbolic_loop_end_can_be_related_to_the_slice_length() {
    for (bound, valid) in [
        ("n === s.len()", true),
        ("n <= s.len()", true),
        ("s.len() < n", false),
        ("n === n", false),
    ] {
        let text = format!(
            "fn read(s: &[u32], n: usize) needs(@({bound})) {{
                for i in 0usize..n {{ let _item = s[i]; }}
            }}"
        );
        let report = proverb_testkit::litmus::report(&text);
        let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        if valid {
            assert!(codes.is_empty(), "{text}: {codes:?}");
        } else {
            assert!(codes.contains(&"P0312"), "{text}: {codes:?}");
        }
    }
}

#[test]
fn generator_loop_instantiates_the_associated_permission() {
    let text = r#"
use std::iter::{Generate, from_fn};
struct Counter { n: usize }
impl Generate for Counter {
    type Output = usize;
    type Needs = ();
    type NeedsMut = ();
    fn generate(&mut self) -> Option<usize> needs(&(), &mut ()) {
        if self.n == 0 { return None; }
        self.n = self.n - 1;
        Some(self.n)
    }
}
fn main() -> u32 {
    for x in from_fn(Counter { n: 3usize }) {
        if x == 1 { return 42; }
    }
    0
}
"#;
    source::compare(text, "returns 42", false);
}

#[test]
fn generator_loop_keeps_the_selected_lifetime() {
    let text = r#"
use std::mem::replace;
use std::iter::{Generate, from_fn};
use std::lifetime::{Lifetime, Alive, RefMut, split_first_ref_mut};
struct Cursor<k: Lifetime, R> {
    source: Option<R>,
}
impl<k: Lifetime> Generate for Cursor<k, RefMut<k, [u32]>> {
    type Output = RefMut<k, u32>;
    type Needs = Alive<k>;
    type NeedsMut = ();

    fn generate(&mut self) -> Option<RefMut<k, u32>> needs(&Alive<k>, &mut ()) {
        let rest = replace(&mut self.source, None);
        match rest {
            None => None,
            Some(parent) => match split_first_ref_mut(parent) {
                None => None,
                Some((x, tail)) => {
                    self.source = Some(tail);
                    Some(x)
                },
            },
        }
    }
}
fn paint<k: Lifetime>(r: RefMut<k, [u32]>) needs(&Alive<k>) {
    let f: Cursor<k, RefMut<k, [u32]>> = Cursor { source: Some(r) };
    for mut x in from_fn(f) {
        *x.deref_mut() = 17;
    }
}
fn main() -> u32 {
    let mut a = [5u32, 8u32, 13u32];
    {
        let s = &mut a[1..];
        using *s.lend_mut() as r {
            paint(r);
        }
    }
    if a[0] == 5 && a[1] == 17 && a[2] == 17 { return 42; }
    0
}
"#;
    source::compare(text, "returns 42", false);
    let bad = text
        .split_once("fn main()")
        .unwrap()
        .0
        .replace(
            "fn paint<k: Lifetime>",
            "fn paint<k: Lifetime, j: Lifetime>",
        )
        .replace(
            "needs(&Alive<k>) {\n    let f:",
            "needs(&Alive<j>) {\n    let f:",
        );
    let report = proverb_testkit::litmus::report(&bad);
    let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
    assert!(codes.contains(&"P0224"), "{codes:?}");
}

#[test]
fn symbolic_loop_updates() {
    let text = r#"
fn write_prefix(s: &mut [u32], n: usize) needs(@(n <= s.len())) {
    let mut bound: @(n <= s.len()) = _;
    for i in 0usize..n {
        s[i] = 17;
        bound = _;
    }
}
"#;
    let report = proverb_testkit::litmus::report(text);
    let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn iterator_paths_cannot_reuse_a_sibling_proof() {
    let text = r#"
fn stale(n: usize) {
    let mut z = 0usize;
    let mut zero: @(z === 0) = _;
    for i in 0usize..n {
        if i == 0 {
            z = 0;
            zero = _;
            continue;
        }
        z = 1;
    }
}
"#;
    let report = proverb_testkit::litmus::report(text);
    let codes: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
    assert!(codes.contains(&"P0312"), "{codes:?}");
}

#[test]
fn binary_search_on_options_and_results_agrees_with_rust() {
    use std::fmt::Write;

    let mut program = String::from(
        r#"
use std::result::Result;

fn found_at(r: Result<usize, usize>, hit: bool, i: usize) -> bool {
    match r { Ok(at) => hit && at == i, Err(at) => !hit && at == i }
}

fn main() -> u32 {
    let options: [Option<u8>; 3] = [None, Some(2), Some(4)];
    let results: [Result<u8, u8>; 4] = [Ok(2), Ok(4), Err(1), Err(3)];
    if !options[..].check_sorted() { return 98; }
    if !results[..].check_sorted() { return 99; }
"#,
    );
    let mut case = 0;
    let mut check = |name: &str, ty: &str, key: String, expected: Result<usize, usize>| {
        case += 1;
        let found = expected.is_ok();
        let index = expected.unwrap_or_else(|i| i);
        writeln!(
            program,
            "    let key{case}: {ty} = {key};
    if !found_at({name}[..].binary_search(&key{case}), {found}, {index}) {{ return {case}; }}"
        )
        .unwrap();
    };
    let options = [None, Some(2u8), Some(4)];
    for key in [None, Some(0), Some(2), Some(3), Some(4), Some(5)] {
        check(
            "options",
            "Option<u8>",
            format!("{key:?}"),
            options.binary_search(&key),
        );
    }
    let results = [Ok(2u8), Ok(4), Err(1u8), Err(3)];
    for key in [
        Ok(0),
        Ok(2),
        Ok(4),
        Ok(5),
        Err(0),
        Err(1),
        Err(2),
        Err(3),
        Err(4),
    ] {
        check(
            "results",
            "Result<u8, u8>",
            format!("{key:?}"),
            results.binary_search(&key),
        );
    }
    program.push_str("    42\n}\n");
    source::compare(&program, "returns 42", false);
}

#[test]
fn ignored_exclusive_error_payload_keeps_its_runtime_destination() {
    source::compare(
        r#"
use std::lifetime::{split_first_ref_mut, Lifetime, RefMut, Alive};
fn first<k: Lifetime>(r: RefMut<k, [u32]>) -> u32 needs(&Alive<k>) {
    match split_first_ref_mut(r) {
        Some((mut head, _tail)) => {
            *head.deref_mut() = 42;
            1
        },
        None => 0,
    }
}
fn main() -> u32 {
    let mut a = [3u32];
    {
        let s = &mut a[1..];
        let n = using *s.lend_mut() as r { first(r) };
        if n != 0 { return 0; }
    }
    {
        let s = &mut a[..];
        let n = using *s.lend_mut() as r { first(r) };
        if n != 1 { return 0; }
    }
    a[0]
}
"#,
        "returns 42",
        false,
    );
}

#[test]
fn a_range_is_borrowed_beside_a_held_or_moved_part_of_its_parent() {
    // the length of `p.x[1..3]` is known only where `p` can be read whole,
    // and the borrow itself never needs that
    for text in [
        "fn f(p: &mut P) -> usize { let y = &mut p.y; let k = n(&p.x[1..3]); y.k = 3; k }",
        "fn f(p: &mut P) -> usize {
             match &mut p.z { Some(z) => { *z = 3; n(&p.x[1..3]) }, None => 0 }
         }",
        "fn f(p: P) -> usize { let _y = p.y; n(&p.x[1..3]) }",
        "fn at(q: &mut Q) -> (k: &mut u32) { &mut q.k }
         fn f(p: &mut P) -> usize {
             let k = &mut *at(&mut p.y);
             let r = n(&p.x[1..3]);
             *k = 3;
             r
         }",
    ] {
        let text = format!(
            "struct Q {{ k: u32 }}
             struct P {{ x: [u32; 4], y: Q, z: Option<u32> }}
             fn n(s: &[u32]) -> usize {{ s.len() }}
             {text}"
        );
        let report = proverb_testkit::litmus::report(&text);
        let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert!(errors.is_empty(), "{text}: {errors:?}");
    }
}

#[test]
fn a_view_of_a_whole_array_writes_the_array() {
    let text = r#"
fn put(s: &mut [u32], i: usize, x: u32) needs(@(i < s.len())) { s[i] = x; }
fn sum(s: &[u32]) -> u32 {
    let mut n = 0u32;
    let mut i = 0usize;
    while i < s.len() { n = n % 1000u32 + s[i] % 1000u32; i = i + 1; }
    n
}
fn fill<const N: usize>(a: &mut [u32; N], x: u32) -> usize {
    let v = &mut a[..];
    let mut i = 0usize;
    while i < v.len() { v[i] = x; i = i + 1; }
    v.len()
}
struct Grid { rows: [[u32; 3]; 2], tag: u32 }
fn main() -> u32 {
    let mut a = [1u32, 2u32, 3u32];
    {
        let v = &mut a[..];
        put(v, 0, 10);
        v[1] = 20;
        let w = &mut v[1..];
        w[1] = 30;
    }
    if a[0] != 10 || a[1] != 20 || a[2] != 30 { return 1; }
    {
        let shared = &a[..];
        if sum(&shared) != 60 || sum(&a[..]) != 60 { return 2; }
    }
    let mut g = Grid { rows: [[0u32; 3]; 2], tag: 7 };
    {
        let row = &mut g.rows[1][..];
        put(row, 2, 9);
    }
    if g.rows[1][2] != 9 || g.rows[0][2] != 0 || g.tag != 7 { return 3; }
    if fill(&mut a, 14) != 3 || sum(&a[0..3]) != 42 { return 4; }
    42
}
"#;
    source::compare(text, "returns 42", false);
}

/// RFC 0106: a range that covers an array has the array's own elements, so
/// what one use of `a[..]` proves holds of the next.
#[test]
fn views_of_a_whole_array_share_their_facts() {
    let program = |body: &str| {
        format!(
            "struct Grid {{ rows: [[u32; 3]; 2] }}
             fn three(s: &[u32]) needs(@(s.len() === 3)) {{}}
             fn nine(x: u32) needs(@(x === 9)) {{}}
             fn touch(_s: &mut [u32]) {{}}
             {body}"
        )
    };
    let search = "let _found =";
    for body in [
        // one loan after another
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; a[..].sort(); {search} a[..].binary_search(&key); }}"
        ),
        // before a view is named, while it is, and after it ends
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; a[..].sort(); let v = &a[..]; {search} v.binary_search(&key); }}"
        ),
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; a[..].sort(); let v = &mut a[..]; {search} v.binary_search(&key); }}"
        ),
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; {{ let v = &mut a[..]; v.sort() }} {search} a[..].binary_search(&key); }}"
        ),
        format!(
            "fn f<const N: usize>(a: &mut [u32; N], key: u32) {{
                 {{ let v = &mut a[..]; v.sort() }} {search} a[..].binary_search(&key);
             }}"
        ),
        // a view of a view, and of part of one
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b;
                 let v = &mut a[..]; v.sort(); let w = &v[..]; {search} w.binary_search(&key);
             }}"
        ),
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b;
                 let v = &mut a[..]; let w = &mut v[1..]; w.sort(); {search} w.binary_search(&key);
             }}"
        ),
        format!(
            "fn f(g: &mut Grid, key: u32) {{
                 let v = &mut g.rows[1][..]; v.sort(); {search} v.binary_search(&key);
             }}"
        ),
        // the view keeps the array's length, whatever a callee says
        "fn f(b: [u32; 3], key: u32) { let mut a = b; let v = &mut a[..]; touch(v); three(&v); }"
            .to_owned(),
        // an element written through the view is the array's
        "fn f() { let mut a = [7u32, 1u32, 2u32]; { let v = &mut a[..]; v[0] = 9; } nine(a[0]); }"
            .to_owned(),
    ] {
        let report = proverb_testkit::litmus::report(&program(&body));
        let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        assert!(errors.is_empty(), "{body}: {errors:?}");
    }
    for body in [
        // a write between the two
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; a[..].sort(); a[0] = 9; {search} a[..].binary_search(&key); }}"
        ),
        // only part of the array was sorted
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; a[0..2].sort(); {search} a[..].binary_search(&key); }}"
        ),
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; {{ let v = &mut a[0..2]; v.sort() }} {search} a[..].binary_search(&key); }}"
        ),
        // the callee does not say what it left
        format!(
            "fn f(b: [u32; 3], key: u32) {{ let mut a = b; a[..].sort(); touch(&mut a[..]); {search} a[..].binary_search(&key); }}"
        ),
        "fn f() { let mut a = [7u32, 9u32, 2u32]; let v = &mut a[..]; touch(v); nine(v[1]); }"
            .to_owned(),
    ] {
        let report = proverb_testkit::litmus::report(&program(&body));
        assert!(report.all().any(|e| e.code == "P0312"), "{body}");
    }
}
