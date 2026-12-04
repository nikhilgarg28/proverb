use proverb_core::generics::specialize::Specialized;
use proverb_resolve::{PackageSource, resolve};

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
fn tick(n: &mut u32) -> u32 { n = n + 1; n }

fn main() -> u32 {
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
    last[0]
}
"#;
    let resolved = resolve(vec![PackageSource {
        name: "arrays".into(),
        standard: false,
        shown_under: "arrays".into(),
        files: vec![("main.prvb".into(), text.into())],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let output = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(output.diags.is_empty(), "{}", output.render(&resolved));
    let special = Specialized::new(&output.program).unwrap();
    for program in [&output.program, special.program()] {
        for optimize in [false, true] {
            let all = [
                ("C", proverb_testkit::run_program(program, optimize, true)),
                (
                    "Cranelift",
                    proverb_testkit::run_cranelift(program, optimize),
                ),
                ("LLVM", proverb_testkit::run_llvm(program, optimize)),
            ];
            for (backend, observed) in all {
                assert_eq!(
                    observed.unwrap(),
                    "returns 42",
                    "{backend}, optimized={optimize}"
                );
            }
        }
    }
}
