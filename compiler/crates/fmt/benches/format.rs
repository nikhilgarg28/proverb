//! A repeatable end-to-end benchmark without filesystem or process startup.
use proverb_fmt::{SourceKind, format_source};
use std::{hint::black_box, time::Instant};

fn measure(name: &str, source: &str, iterations: usize) {
    let run = || black_box(format_source(black_box(source), SourceKind::Module).unwrap());
    run();
    let mut samples = [0.0; 5];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..iterations {
            run();
        }
        *sample = start.elapsed().as_secs_f64() / iterations as f64;
    }
    samples.sort_by(f64::total_cmp);
    let median = samples[2];
    println!(
        "{name}: {} bytes, {:.1} us/file, {:.2} MiB/s",
        source.len(),
        median * 1e6,
        source.len() as f64 / median / 1048576.0
    );
}

fn main() {
    measure(
        "small edit",
        "fn first(v:&Vec<u32>)->u32 needs(@(v.len()>0)){v[0]}",
        1000,
    );
    measure(
        "binary search",
        include_str!("../../../../examples/binary_search.prvb"),
        100,
    );
    let large = include_str!("../../../../std/prim.prvb");
    measure("generated, clean", large, 2);
    measure("generated, changed", &large.replace("    ", "  "), 2);
}
