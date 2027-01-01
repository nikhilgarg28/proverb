use std::cell::Cell;
thread_local!(static FAILED: Cell<bool> = const { Cell::new(false) });
/// Only a failed check of a test may unwind. Any other panic ends the process.
pub fn strict() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let old = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            old(info);
            if !FAILED.take() {
                std::process::abort();
            }
        }));
    });
}
#[track_caller]
pub fn fail(what: std::fmt::Arguments) -> ! {
    FAILED.set(true);
    panic!("{what}")
}
macro_rules! assert {
    ($c:expr) => {
        if !$c {
            $crate::testing::fail(format_args!("assertion failed: {}", stringify!($c)))
        }
    };
}
pub(crate) use assert;
