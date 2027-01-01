//! Embed the source of the standard library, `std/` at the top of the
//! repository, and of the crate below it, `foundation/`, so that the
//! compiler carries the libraries it was built with.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

// Resolve depends on the embedded library. Compile just its source loader
// here so the build uses the same cfg, path, and spec rules without a cycle.
#[allow(dead_code)] // Embedded input is only needed in the compiler.
#[path = "../resolve/src/organization.rs"]
pub mod organization;
#[path = "../resolve/src/source.rs"]
pub mod source;

// Cargo runs build scripts from the package root. Keep watched paths
// relative so sharing a target between worktrees cannot pin one checkout.
fn embed(
    dir: &str,
    name: &str,
    configurations: &[proverb_syntax::configuration::Configuration],
    out: &mut String,
) {
    let root = Path::new("../../..").join(dir);
    println!("cargo:rerun-if-changed={}", root.display());
    let root = root.canonicalize().expect("library directory");
    // every file that a build can have, whatever it is configured for
    let files: std::collections::BTreeSet<_> = configurations
        .iter()
        .flat_map(|configuration| {
            organization::read_crate(&root, Path::new("lib.prvb"), dir, configuration)
                .expect("load production library modules")
                .modules
        })
        .map(|m| {
            m.physical_path
                .strip_prefix(&root)
                .expect("library module")
                .to_str()
                .expect("UTF-8 module path")
                .replace('\\', "/")
        })
        .collect();
    writeln!(out, "pub static {name}: &[(&str, &str)] = &[").expect("writing to a string");
    for rel in files {
        let source = format!("/../../../{dir}/{rel}");
        writeln!(
            out,
            r#"    ({rel:?}, include_str!(concat!(env!("CARGO_MANIFEST_DIR"), {source:?}))),"#
        )
        .expect("writing to a string");
    }
    out.push_str("];\n");
}

fn main() {
    let mut out = String::new();
    let standard = [organization::standard_configuration(false)];
    embed("std", "FILES", &standard, &mut out);
    // `foundation` (RFC 0082), the crate below `std`.
    let foundation =
        proverb_target::AsmArch::ALL.map(|arch| organization::foundation_configuration(Some(arch)));
    embed("foundation", "FOUNDATION_FILES", &foundation, &mut out);
    let dest = PathBuf::from(std::env::var("OUT_DIR").expect("set by cargo")).join("files.rs");
    std::fs::write(&dest, out).unwrap_or_else(|e| panic!("cannot write {}: {e}", dest.display()));
}
