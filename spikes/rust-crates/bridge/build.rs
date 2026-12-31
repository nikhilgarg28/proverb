//! The program links rustc's own library, which lies in the toolchain.
fn main() {
    let rustc = std::env::var("RUSTC").unwrap();
    let root = std::process::Command::new(rustc).args(["--print", "sysroot"]).output().unwrap().stdout;
    println!("cargo::rustc-link-arg=-Wl,-rpath,{}/lib", String::from_utf8(root).unwrap().trim());
    println!("cargo::rerun-if-changed=build.rs");
}
