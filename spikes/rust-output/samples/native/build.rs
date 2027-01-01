fn main() {
    println!("cargo::rerun-if-changed=libanswer.a");
    println!(
        "cargo::rustc-link-search=native={}",
        env!("CARGO_MANIFEST_DIR")
    );
    println!("cargo::rustc-link-lib=static=answer");
}
