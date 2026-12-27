//! The type identity used in one row of coerce.match.
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn type_keys_include_names_arguments_and_array_lengths() {
    runs::runs(
        r#"
use foundation::marker::{same_type, Typed};
use std::alloc::Malloc;
use std::vec::Vec;

struct Left {
    x: u32,
}

struct Right {
    x: u32,
}

struct Buffer<const N: usize> {
    data: [u8; N],
}

fn word<T: Typed>() -> bool {
    same_type<T, u32>()
}

fn forward<T: Typed>() -> bool {
    word<T>()
}

fn main() -> u32 {
    if !forward<u32>() || forward<i32>() || forward<f32>() {
        return 1;
    }
    if same_type<[u8; 4], [u8; 8]>() || same_type<Left, Right>() {
        return 2;
    }
    if same_type<Vec<u8, Malloc>, Vec<u32, Malloc>>() {
        return 3;
    }
    if !same_type<Vec<u8, Malloc>, Vec<u8, Malloc>>() {
        return 4;
    }
    if same_type<Buffer<4>, Buffer<8>>() || !same_type<Buffer<4>, Buffer<4>>() {
        return 5;
    }
    42
}
"#,
    );
}

#[test]
fn a_lifetime_in_a_type_argument_has_no_key() {
    runs::refused(
        include_str!("../../../../litmus/coerce/same-type-lifetime.reject.prvb"),
        "P0225",
        "Typed",
    );
}

#[test]
fn the_logic_distinguishes_array_lengths() {
    runs::refused(
        include_str!("../../../../litmus/coerce/same-type-lengths.reject.prvb"),
        "P0312",
        "prove",
    );
}
