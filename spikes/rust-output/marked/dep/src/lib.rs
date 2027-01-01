pub fn boom(b: bool) -> u32 {
    if b {
        panic!("from the crate")
    }
    7
}
pub fn thread() {
    let _ = std::thread::spawn(|| {
        boom(true);
    })
    .join();
}
pub fn caught() {
    let _ = std::panic::catch_unwind(|| {
        boom(true);
    });
}
pub fn resumed() {
    let _ = std::panic::catch_unwind(|| {
        std::panic::resume_unwind(Box::new(1));
    });
}
#[track_caller]
pub fn tc() {
    panic!("track")
}

// Catch a callback panic while a write is incomplete.
pub fn during(f: impl FnOnce()) -> u32 {
    let mut x = 1;
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        x = 0;
        f();
        x += 1;
    }));
    x
}
