use std::cell::Cell;
thread_local!(static FAILED: Cell<bool> = const { Cell::new(false) });

pub(crate) fn strict() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !FAILED.try_with(Cell::take).unwrap_or(false) {
                std::process::abort();
            }
            report(info);
        }));
    });
}

#[track_caller]
pub(crate) fn fail(message: &'static str) -> ! {
    FAILED.set(true);
    panic!("{message}")
}

macro_rules! assert {
    ($condition:expr $(,)?) => {
        if !$condition {
            $crate::testing::fail(concat!("assertion failed: ", stringify!($condition)))
        }
    };
}
pub(crate) use assert;
