// LMDB uses the Windows security descriptor API for its interprocess lock.
fn main() {
    if std::env::var_os("CARGO_CFG_WINDOWS").is_some() {
        println!("cargo::rustc-link-lib=advapi32");
    }
}
