//! Type identity, part comparison and execution of coerce.value.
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

#[test]
fn wrappers_borrows_and_regrouping_preserve_parts() {
    runs::runs(
        r#"
use foundation::mem::Coerce;
use foundation::marker::{Typed, same_type};

#[repr(transparent)]
struct Word {
    value: u32,
}

#[repr(transparent)]
struct NonZero {
    n: u32,
    h: @(n !== 0),
}

fn checked(n: &u32) -> &NonZero needs(@(n !== 0)) {
    n.coerce_ref()
}

fn flat<T: ?Discard>(xs: [[T; 3]; 2]) -> [T; 6] {
    xs.coerce()
}

fn flatten(xs: &mut [[u32; 3]]) -> &mut [u32] {
    xs.coerce_mut()
}

fn word<T: Copy + Typed>(x: T) -> u32 {
    if same_type<T, u32>() {
        x.coerce()
    } else {
        3
    }
}

fn main() -> u32 {
    if word(33i32) != 3 {
        return 2;
    }
    let mut g = [[1u32, 2, 3], [4u32, 5, 6]];
    {
        let s = &mut flatten(&mut g[..]);
        if s.len() != 6 {
            return 1;
        }
        s[4] = 42;
    }
    let mut w: Word = 12u32.coerce();
    {
        let x = &mut w.coerce_mut<u32>();
        let flattened = flat(g);
        x = flattened[4];
    }
    let a: u32 = w.coerce();
    if a == 0 {
        return 7;
    }
    word(checked(&a).n)
}
"#,
    );
}

#[test]
fn a_mismatch_names_the_innermost_pair() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(transparent)]
struct Word { value: u32 }
fn wrong(a: [[Word; 2]; 2]) -> [f32; 4] { a.coerce() }
fn main() {}
"#,
        "P0312",
        "the inner types `u32` and `f32` do not match",
    );
}

#[test]
fn no_hole_opens_the_opaque_relation() {
    runs::refused(
        r#"
use foundation::mem::coerces;
logic fn fake() -> @(coerces<bool, u8>()) {
    prove!(coerces<bool, u8>())
}
fn main() {}
"#,
        "P0312",
        "no fact",
    );
}

#[test]
fn zero_sized_slices_count_parts() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

fn join(g: &[[(); 3]]) -> &[()] needs(@(g.len() * 3 <= usize::MAX)) {
    g.coerce_ref()
}

fn cut(s: &[()]) -> &[[(); 2]] needs(@(s.len() % 2 === 0)) {
    s.coerce_ref()
}

fn main() -> u32 {
    let grid = [[(); 3]; 2];
    let units = [(); 6];
    let joined = &join(&grid[..]);
    if joined.len() != 6 {
        return 11;
    }
    let rows = &cut(&units[..]);
    if rows.len() != 3 {
        return 12;
    }
    42
}
"#,
    );
}

#[test]
fn transparent_text_keeps_its_descriptor() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

#[repr(transparent)]
struct Path {
    text: str,
}

fn path(s: &str) -> &Path {
    s.coerce_ref()
}

fn text(p: &Path) -> &str {
    p.coerce_ref()
}

fn main() -> u32 {
    let n = &path("hello");
    if n.text.len() != 5 {
        return 5;
    }
    let s = &text(&n);
    if s.len() != 5 {
        return 6;
    }
    42
}
"#,
    );
}
