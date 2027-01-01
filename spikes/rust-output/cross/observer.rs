use std::panic::{self, AssertUnwindSafe, catch_unwind, resume_unwind};
struct Observer;
impl Drop for Observer {
    fn drop(&mut self) {
        eprintln!("drop={}", cursors::read())
    }
}
struct Panicking;
impl Drop for Panicking {
    fn drop(&mut self) {
        panic!("dropping capture")
    }
}
fn trial() {
    let mode = std::env::var("PANIC_CASE").unwrap();
    let mut x = 1u32;
    panic::set_hook(Box::new(|_| std::process::abort()));
    panic::set_hook(Box::new(|_| eprintln!("hook={}", cursors::read())));
    let r = catch_unwind(AssertUnwindSafe(|| {
        let mut event = Some(Panicking);
        if mode != "implicit" {
            std::mem::forget(event.take());
        }
        cursors::replace(&mut x, move || {
            let _d = Observer;
            let _capture = event;
            eprintln!("reenter={}", cursors::read());
            let other = std::thread::spawn(cursors::read).join().unwrap();
            eprintln!("concurrent={other}");
            match &mode[..] {
                "panic" => panic!("no"),
                "nested" => {
                    let _ = catch_unwind(|| panic!("nested"));
                }
                "rethrow" => resume_unwind(catch_unwind(|| panic!("rethrow")).unwrap_err()),
                "resume" => resume_unwind(Box::new(1)),
                "source" => std::process::abort(),
                "direct" | "implicit" => {}
                _ => unreachable!(),
            }
        });
    }));
    eprintln!("caught={} x={}", r.is_err(), x);
    assert!(r.is_ok() && x == 1);
}
