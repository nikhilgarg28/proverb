#[cfg(test)] mod testing;
pub fn work(x: &mut u32, b: bool) { *x = 0; dep::boom(b); *x = 1; }
pub fn same_file(x: &mut u32) { *x = 0; if *x == 0 { panic!("production") } *x = 1; }
#[cfg(test)]
mod tests {
    use crate::testing::{self, assert};
    fn c(f: impl FnOnce()) { let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)); }
    #[test] fn good() { testing::strict(); let mut x = 1; super::work(&mut x, false); assert!(x == 1); }
    #[test] fn own_assert() { testing::strict(); assert!(1 == 2); }
    #[test] fn zlast() { testing::strict(); assert!(1 == 1); }
    #[test] #[ignore] fn from_crate() { testing::strict(); let mut x = 1; super::work(&mut x, true); }
    #[test] #[ignore] fn on_thread() { testing::strict(); dep::thread(); }
    #[test] #[ignore] fn caught() { testing::strict(); dep::caught(); }
    #[test] #[ignore] fn samefile() { testing::strict(); c(|| super::same_file(&mut 1)); }
    #[test] #[ignore] fn tracked() { testing::strict(); c(|| dep::tc()); }
    #[test] #[ignore] fn after_failed() { testing::strict(); c(|| assert!(1 == 2)); c(|| dep::tc()); }
}
