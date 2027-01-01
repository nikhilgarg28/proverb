pub fn work(x: &mut u32, b: bool) {
    *x = 0;
    dep::boom(b);
    *x = 1;
}
#[cfg(test)]
mod tests {
    // In tests a panic that is not the test's own assertion ends the process before anything unwinds.
    pub(super) fn strict() {
        static ONCE: std::sync::Once = std::sync::Once::new();
        ONCE.call_once(|| {
            let old = std::panic::take_hook();
            std::panic::set_hook(Box::new(move |info| {
                old(info);
                if info.location().is_none_or(|l| l.file() != file!()) {
                    use std::io::Write;
                    let _ = writeln!(
                        std::io::stderr(),
                        "STOPPED in {:?}: {info}",
                        std::thread::current().name()
                    );
                    std::process::abort();
                }
            }));
        });
    }
    #[test]
    fn good() {
        strict();
        let mut x = 1;
        super::work(&mut x, false);
        assert_eq!(x, 1);
    }
    #[test]
    fn own_assert() {
        strict();
        assert_eq!(1, 2);
    }
    #[test]
    #[ignore]
    fn from_crate() {
        strict();
        let mut x = 1;
        super::work(&mut x, true);
    }
    #[test]
    #[ignore]
    fn on_thread() {
        strict();
        dep::thread();
    }
    #[test]
    #[ignore]
    fn caught() {
        strict();
        dep::caught();
    }
    #[test]
    #[ignore]
    fn resumed() {
        strict();
        dep::resumed();
    }
}

// Same physical file as the tests. A production operation can fail here.
pub fn own_code(x: &mut u32) {
    *x = 0;
    panic!("ordinary operation");
}
#[cfg(test)]
mod extra {
    fn caught(f: impl FnOnce(&mut u32)) {
        let mut x = 1;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&mut x)));
        println!("caught={} x={x}", result.is_err());
        assert!(result.is_err() && x == 0);
    }
    #[test]
    fn same_file() {
        super::tests::strict();
        caught(super::own_code);
    }
    #[test]
    fn tracked() {
        super::tests::strict();
        caught(|x| {
            *x = 0;
            dep::tracked();
        });
    }
    #[test]
    fn resume() {
        super::tests::strict();
        caught(dep::resume_after_write);
    }
    #[test]
    fn replaced() {
        super::tests::strict();
        std::panic::set_hook(Box::new(|_| {}));
        caught(|x| super::work(x, true));
    }
    #[test]
    fn reported() -> Result<(), &'static str> {
        super::tests::strict();
        Err("test expectation failed")
    }
    #[test]
    fn z_later() {
        super::tests::strict();
        println!("later ran");
    }
}
