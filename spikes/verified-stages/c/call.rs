//! Calls the compiled resolver from Rust, and compares it with the generated
//! Rust: the same answers, and the time of one call.

use std::hint::black_box;
use std::time::Instant;

mod ffi {
    unsafe extern "C" {
        pub fn scopes_resolve(
            kinds: *const u32,
            kinds_len: usize,
            names: *const u32,
            names_len: usize,
            i: usize,
            name: u32,
            out: *mut usize,
        ) -> bool;
    }
}

#[allow(unused)]
mod generated {
    include!("../rust/generated/scopes.rs");

    // `resolve` is private in Proverb, and so in the generated file
    pub fn lookup(kinds: &[u32], names: &[u32], i: usize, name: u32) -> Option<usize> {
        resolve(kinds, names, i, name)
    }
}

/// The wrapper a Rust caller would use. The asserts are the `needs` of
/// `resolve`, which nothing else checks here.
#[inline(never)]
fn resolve(kinds: &[u32], names: &[u32], i: usize, name: u32) -> Option<usize> {
    assert!(i <= kinds.len() && kinds.len() == names.len());
    let mut out = 0;
    // SAFETY: the pointers and lengths are those of two live slices.
    let found = unsafe {
        ffi::scopes_resolve(
            kinds.as_ptr(),
            kinds.len(),
            names.as_ptr(),
            names.len(),
            i,
            name,
            &mut out,
        )
    };
    found.then_some(out)
}

fn compare_answers() {
    const KINDS: [u32; 5] = [1, 2, 3, 3, 4];
    const NAMES: [u32; 5] = [0, 0, 7, 8, 7];
    let mut lookups = 0;
    for len in 0..=6u32 {
        for code in 0..5usize.pow(len) {
            let digits = (0..len).map(|x| code / 5usize.pow(x) % 5);
            let kinds: Vec<u32> = digits.clone().map(|d| KINDS[d]).collect();
            let names: Vec<u32> = digits.map(|d| NAMES[d]).collect();
            for i in 0..=kinds.len() {
                for name in [7, 8] {
                    assert_eq!(
                        resolve(&kinds, &names, i, name),
                        generated::lookup(&kinds, &names, i, name)
                    );
                    lookups += 1;
                }
            }
        }
    }
    println!("{lookups} lookups, all the same");
}

fn time(what: &str, f: fn(&[u32], &[u32], usize, u32) -> Option<usize>) {
    const CALLS: u32 = 20_000_000;
    let (kinds, names) = ([3, 1, 2, 1, 2, 1, 2, 4], [7, 0, 0, 0, 0, 0, 0, 7]);
    let start = Instant::now();
    for _ in 0..CALLS {
        assert_eq!(
            black_box(f)(black_box(&kinds), black_box(&names), 7, 7),
            Some(0)
        );
    }
    println!(
        "{what}: {:.1} ns per lookup",
        start.elapsed().as_nanos() as f64 / f64::from(CALLS)
    );
}

fn main() {
    compare_answers();
    time("C behind FFI", resolve);
    time("generated Rust", generated::lookup);
}
