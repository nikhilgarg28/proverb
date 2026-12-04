fn fib(n: u32) -> u32 {
    match n { 0 | 1 => n, _ => fib(n - 1) + fib(n - 2) }
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 46);
    fib(n)
}
