// Counterfactual for Rust's recursive Fibonacci. Expose one additional
// level at both call sites, using the original arithmetic on valid inputs.
#[inline(always)]
fn step(n: u32) -> u32 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

fn fib(n: u32) -> u32 {
    if n < 2 { n } else { step(n - 1) + step(n - 2) }
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 46);
    fib(n)
}
