//! A Rust panic while Proverb holds a value that has to be given back.

pub mod desk;
pub mod work;

#[cfg(test)]
mod tests {
    use crate::work::Desk;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::process::Command;

    /// Without a guard in `visit` this would catch the panic, and go on with
    /// a key that nobody gave back.
    #[test]
    fn the_program_ends_before_a_key_is_lost() {
        const CHILD: &str = "PANICS_CHILD";
        if std::env::var_os(CHILD).is_some() {
            let mut desk = Desk::new();
            let caught = catch_unwind(AssertUnwindSafe(|| desk.visit(13)));
            println!("went on: {}, {} out", caught.is_err(), desk.out);
            return;
        }
        let run = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "--nocapture", "tests::the_program_ends_before_a_key_is_lost"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&run.stdout);
        assert!(!run.status.success() && !said.contains("went on"), "{said}");
    }

    #[test]
    fn a_visit_without_a_panic() {
        let mut desk = Desk::new();
        desk.visit(1);
        assert_eq!(desk.out, 0);
    }
}
