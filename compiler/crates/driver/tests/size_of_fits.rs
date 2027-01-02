//! `size_of` and `align_of` say that their type fits the target
//! (`mach.value.fits`): proofs rely on it, so no backend may build a call at
//! a type that does not, wherever in the type the size that is too large is.
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

use workspace::Workspace;

#[test]
fn a_size_comes_with_the_fact_that_its_type_fits() {
    runs::runs(
        r#"
use foundation::mem::{align_of, layout_align, layout_fits, layout_size, size_of};

fn size<T: ?Discard + ?Send>() -> (n: usize) gives(@(n === layout_size<T>()), @(layout_fits<T>())) {
    size_of<T>()
}
fn align<T: ?Discard + ?Send>() -> (n: usize) gives(@(n === layout_align<T>()), @(layout_fits<T>())) {
    align_of<T>()
}
fn main() -> u32 {
    if size<[u32; 10]>() == 40 && align<u16>() == 2 { 42 } else { 1 }
}
"#,
    );
}

#[test]
fn a_type_without_a_known_size_says_nothing() {
    runs::refused(
        r#"
use foundation::mem::layout_fits;

fn fits<T: ?Discard + ?Send>() gives(@(layout_fits<T>())) {}
fn main() {}
"#,
        "P0312",
        "",
    );
}

#[test]
fn no_backend_builds_a_size_that_does_not_fit() {
    const HUGE: &str = "[u64; 1152921504606846976]";
    let types = [
        HUGE.to_string(),
        // of no bytes in all
        format!("[{HUGE}; 0]"),
        "Holds".to_string(),
        "Two".to_string(),
        "Arm".to_string(),
        "NoArm".to_string(),
        "(u8, Option<Holds>)".to_string(),
    ];
    let mut failures = vec![];
    for of in ["size_of", "align_of"] {
        for ty in &types {
            let w = Workspace::new();
            // the number is not used, which an optimizer could drop
            w.write(
                "main.prvb",
                &format!(
                    "use foundation::mem::{of};\n\
                     struct Holds {{ n: u8, none: [{HUGE}; 0] }}\n\
                     struct Two {{ a: [u8; 4611686018427387904], b: [u8; 4611686018427387904] }}\n\
                     enum Arm {{ A, B({HUGE}) }}\n\
                     enum NoArm {{ A, B(([{HUGE}; 0], !)) }}\n\
                     fn ask<T: ?Discard + ?Send>() {{ let _n = {of}<T>(); }}\n\
                     fn main() {{ ask<{ty}>(); }}"
                ),
            );
            for backend in ["c", "cranelift", "llvm"] {
                let out = w.run(&["build", "--backend", backend, "main.prvb", "-o", "out"]);
                let found = String::from_utf8_lossy(&out.stderr);
                if out.status.success() || !found.contains("error[P0901]") {
                    failures.push(format!("{of} {ty} on {backend}:\n{found}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
