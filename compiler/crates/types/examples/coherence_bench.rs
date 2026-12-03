//! Repeatable type-stage workload; resolution is outside the timing.
use proverb_resolve::{PackageSource, resolve};
use std::{hint::black_box, time::Instant};
fn main() {
    let mut source = String::from("trait Family<T> {}\n");
    for n in 0..500 {
        source.push_str(&format!(
            "struct S{n} {{}} impl Family<u32> for S{n} {{}} impl Family<bool> for S{n} {{}}\n"
        ));
    }
    let resolved = resolve(PackageSource::from_example(&source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let best = (0..20)
        .map(|_| {
            let start = Instant::now();
            let c = proverb_types::check(black_box(&resolved), 1);
            assert_eq!(c.errors(), 0, "{}", c.render(&resolved));
            start.elapsed()
        })
        .min()
        .unwrap();
    println!(
        "1000 impls, type stage, one thread: {} us",
        best.as_micros()
    );
}
