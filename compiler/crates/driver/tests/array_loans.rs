//! A checked array place borrows the slice's storage and access mode.
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn a_lower_bound_is_not_the_requested_width() {
    runs::refused(
        include_str!("../../../../litmus/types-slice/array-loan-width.reject.prvb"),
        "P0312",
        "prove",
    );
}

#[test]
fn whole_and_partial_writes_preserve_the_surrounding_elements() {
    runs::runs(
        r#"
use std::slice::{as_array, as_mut_array};

fn replace<T: Copy, const N: usize>(s: &mut [T], value: [T; N])
    needs(@(s.len() === N))
{
    as_mut_array<T, N>(&mut s) = value;
}

fn main() -> u32 {
    let mut xs = [7u32, 8, 9, 10];
    replace<u32, 2>(&mut xs[1..3], [40, 41]);
    {
        let a = &mut xs[1..3].as_mut_array<2>();
        a[1] = 42;
    }
    let empty = &as_array<u32, 0>(&xs[4..4]);
    if empty.len() != 0 || xs[0] != 7 || xs[1] != 40 || xs[3] != 10 {
        return 1;
    }
    xs[2]
}
"#,
    );
}
