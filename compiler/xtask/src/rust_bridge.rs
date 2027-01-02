//! `cargo xtask rust-bridge`: builds the program that looks into Rust crates
//! for `proverb`, and puts it beside each `proverb` that was built here. It
//! uses rustc's own libraries, so it is no member of the workspace, and it
//! needs `rustup component add rustc-dev llvm-tools`.

use std::fs;
use std::path::Path;
use std::process::Command;

pub fn build(root: &Path) -> bool {
    let target = root.join("compiler/target");
    let built = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
        .args(["build", "--release", "--locked", "--target-dir"])
        .arg(target.join("rust-bridge"))
        .current_dir(root.join("compiler/crates/rust_bridge"))
        .env("RUSTC_BOOTSTRAP", "1")
        .status();
    if !built.is_ok_and(|status| status.success()) {
        eprintln!("error: it needs `rustup component add rustc-dev llvm-tools`");
        return false;
    }
    let name = format!("proverb-rust-bridge{}", std::env::consts::EXE_SUFFIX);
    let made = target.join("rust-bridge/release").join(&name);
    for profile in ["debug", "release", "tuned/release"] {
        let folder = target.join(profile);
        if !folder.is_dir() {
            continue;
        }
        // Written aside and renamed, since a build may be running the old one.
        let (aside, to) = (folder.join(format!("{name}.new")), folder.join(&name));
        if let Err(error) = fs::copy(&made, &aside).and_then(|_| fs::rename(&aside, &to)) {
            eprintln!("error: {}: {error}", to.display());
            return false;
        }
        println!("{}", to.display());
    }
    true
}
