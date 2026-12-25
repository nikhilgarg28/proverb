//! Reading `f<T>(x)` against `a < b` (`syntax.expr.generic-args`) takes
//! time linear in the text: each `<` is scanned once, and a try of type
//! arguments is made at most once per `<`. These texts were quadratic or
//! exponential before the scan; the test fails if growth stops being linear.

use proverb_syntax::parse;
use std::time::{Duration, Instant};

fn time(text: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(parse(text));
    start.elapsed()
}

/// Quadrupling the text must not take much more than four times as long.
/// A quadratic parse takes sixteen times, an exponential one far more.
///
/// Compares the fastest parse of each text, of three at least. Other work on
/// the machine can slow down every parse of one of them, so where they are
/// too far apart, both are parsed again before that counts.
fn linear(name: &str, text: impl Fn(usize) -> String) {
    let texts = [text(1000), text(4000)];
    let mut fastest = [Duration::MAX; 2];
    for round in 1..=30 {
        for (fastest, text) in fastest.iter_mut().zip(&texts) {
            *fastest = time(text).min(*fastest);
        }
        let [small, large] = fastest;
        if round >= 3 && large < small.max(Duration::from_micros(200)) * 10 {
            return;
        }
    }
    let [small, large] = fastest;
    panic!("{name}: {small:?} for 1000, {large:?} for 4000");
}

#[test]
fn comparisons_joined_by_and_or_or() {
    linear("&&", |n| {
        format!("fn f() {{ let x = a < b{}; }}\n", " && a < b".repeat(n))
    });
    linear("||", |n| {
        format!("fn f() {{ let x = a < b{}; }}\n", " || a < b".repeat(n))
    });
    linear("calls", |n| {
        format!(
            "fn f() {{ let x = g(a < b, c > d){}; }}\n",
            " + g(a < b, c > d)".repeat(n)
        )
    });
}

#[test]
fn comparisons_with_blocks_between() {
    // each level was read twice by the level around it
    let nested = |depth: usize| {
        let mut e = "0".to_string();
        for _ in 0..depth {
            e = format!("a < {{ {e} }} > b");
        }
        format!("fn f() {{ let x = {e}; }}\n")
    };
    let start = Instant::now();
    parse(&nested(64));
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "{:?}",
        start.elapsed()
    );
    // the same with arguments that pass the scan but not the parse
    let passing = |depth: usize| {
        let mut e = "0".to_string();
        for _ in 0..depth {
            e = format!("a < T, {{ {e} }} U > (b)");
        }
        format!("fn f() {{ let x = {e}; }}\n")
    };
    let start = Instant::now();
    parse(&passing(64));
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "{:?}",
        start.elapsed()
    );
}
