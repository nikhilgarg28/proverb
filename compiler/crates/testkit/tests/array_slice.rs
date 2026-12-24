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
