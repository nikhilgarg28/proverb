//! `Type::NAME`, a constant an implementation declares (`items.impl.const`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

#[test]
fn a_constant_of_a_type_without_arguments_is_its_value() {
    runs(
        "struct Page { n: u32 }
impl Page { const SIZE: u32 = 42; }
fn main() -> u32 { Page::SIZE }",
    );
}

/// Which implementation declares the constant depends on the arguments, so
/// another's value never stands in for it.
#[test]
fn a_constant_of_other_arguments_is_never_taken() {
    for uses in ["W<u32>::K", "W<u64>::K", "W<u8>::K"] {
        let program = format!(
            "struct W<T> {{ v: T }}
impl W<u32> {{ const K: u32 = 1; }}
impl W<u64> {{ const K: u32 = 2; }}
fn main() -> u32 {{ {uses} }}"
        );
        refused(&program, "P0300", "");
    }
}
