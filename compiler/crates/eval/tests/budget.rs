//! Each limit of the budget, exceeded by a program from source; and live
//! memory, not memory ever allocated, counts against it.

use proverb_eval::{Limit, Limits, Outcome, Run, run_main};
use proverb_resolve::{PackageSource, resolve};

fn run(text: &str, limits: Limits) -> Run {
    let resolved = resolve(vec![PackageSource {
        name: "budget".into(),
        standard: false,
        shown_under: "budget".into(),
        files: vec![("main.prvb".into(), text.into())],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let output = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(output.diags.is_empty(), "{}", output.render(&resolved));
    proverb_core::check_program(&output.program).unwrap();
    let program = output.program;
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || run_main(&program, limits))
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn a_loop_that_does_not_end_runs_out_of_steps() {
    let r = run(
        "fn spin() -> u32 { let mut n = 0u32; while n < 1 { n = n * 1; } n }
         fn main() -> u32 { spin() }",
        Limits::default(),
    );
    assert_eq!(r.outcome, Outcome::Exhausted(Limit::Steps));
    assert_eq!(r.steps, Limits::default().steps + 1);
    assert_eq!(r.calls, ["spin"]);
}

#[test]
fn deep_recursion_runs_out_of_depth() {
    let text = "fn down(n: u32) -> u32 { if n == 0 { 7 } else { down(n - 1) } }
                fn main() -> u32 { down(N) }";
    let r = run(&text.replace('N', "500"), Limits::default());
    assert_eq!(r.outcome.show(), "returns 7");
    let r = run(&text.replace('N', "600"), Limits::default());
    assert_eq!(r.outcome, Outcome::Exhausted(Limit::Depth));
    assert_eq!(r.calls.len(), Limits::default().depth - 1);
    assert!(r.calls.iter().all(|c| c == "down"));
}

#[test]
fn a_large_array_runs_out_of_memory() {
    let r = run(
        "fn main() -> u32 { let a = [1u32; 100000000]; a[0] }",
        Limits::default(),
    );
    assert_eq!(r.outcome, Outcome::Exhausted(Limit::Memory));
}

#[test]
fn memory_is_what_is_live() {
    // Each array is about 4 MiB of values; twenty of them are made, one at
    // a time, under a budget of 16 MiB.
    let limits = Limits {
        memory: 16 << 20,
        ..Limits::default()
    };
    let r = run(
        "fn make(i: u32) -> u32 { let b = [i; 100000]; b[5] }
         fn main() -> u32 {
             let mut last = 0u32;
             let mut i = 0u32;
             while i < 20 { last = make(i); i = i + 1; }
             last
         }",
        limits,
    );
    assert_eq!(r.outcome.show(), "returns 19");
    let r = run(
        "fn main() -> u32 { let a = [0u32; 100000]; let b = [1u32; 100000];
                            let c = [2u32; 100000]; let d = [3u32; 100000];
                            let e = [4u32; 100000]; a[0] + e[0] }",
        Limits {
            memory: 12 << 20,
            ..limits
        },
    );
    assert_eq!(r.outcome, Outcome::Exhausted(Limit::Memory));
}

#[test]
fn a_run_records_the_functions_it_called() {
    let r = run(
        "fn one() -> u32 { 1 }
         fn two() -> u32 { one() + one() }
         fn unused() -> u32 { 3 }
         fn main() -> u32 { two() }",
        Limits::default(),
    );
    assert_eq!(r.outcome.show(), "returns 2");
    assert_eq!(
        r.reads.iter().map(String::as_str).collect::<Vec<_>>(),
        ["one", "two"]
    );
}
