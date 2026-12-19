//! The stamp of the checked standard library: a digest of everything that
//! can change what `proverb_sysroot::build` makes. That is the standard
//! library's source (`std/` and `foundation/`), every compiler crate whose code runs to make
//! it, and `Cargo.lock`. A library stored under another stamp is rebuilt,
//! never used; a change elsewhere (code generation, the driver) keeps it.
//!
//! The crates downstream of the library are listed to be left out, so a
//! new crate is in the stamp until it is listed here: a forgotten entry
//! rebuilds the library more often than needed, never less.

mod stamp;
use std::path::PathBuf;

fn main() {
    let here = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("set by cargo"));
    let compiler = here
        .join("../..")
        .canonicalize()
        .expect("the compiler workspace");
    let repository = compiler.parent().expect("the repository");
    let key = stamp::compute(repository, |root| {
        println!("cargo:rerun-if-changed={}", root.display())
    });
    let out = PathBuf::from(std::env::var("OUT_DIR").expect("set by cargo"));
    std::fs::write(out.join("stamp.rs"), format!("{key:?}")).expect("the stamp is written");
}
