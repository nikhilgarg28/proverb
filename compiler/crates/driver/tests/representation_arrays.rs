//! RFC 0187: arrays inside records and slices, and the count of a slice.
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn a_record_carries_an_entire_array_through_a_view_and_a_move() {
    runs::runs(
        r#"
use foundation::mem::{Coerce, reinterpret};

#[repr(C)]
struct Local { code: u8, words: [[u32; 2]; 2] }
#[repr(C)]
struct Wire { tag: u8, data: [[u32; 2]; 2] }

fn main() -> u32 {
    let a = Local { code: 3, words: [[1u32, 2], [3, 42]] };
    {
        let b = &*a.coerce_ref<Wire>();
        if b.tag != 3 || b.data[0][1] != 2 { return 1; }
    }
    let image: Snap<Wire> = Wire { tag: snap!(a).code, data: snap!(a).words };
    let w = reinterpret(a, image);
    w.data[1][1]
}
"#,
    );
}

#[test]
fn an_empty_array_keeps_its_element_type() {
    runs::refused(
        r#"
use foundation::mem::Coerce;

#[repr(C)]
struct Source { empty: [u8; 0], id: u32 }
#[repr(C)]
struct Target { empty: [i8; 0], id: u32 }

fn change(x: Source) -> Target { x.coerce() }
fn main() {}
"#,
        "P0312",
        "do not match",
    );
}

#[test]
fn a_view_of_a_slice_keeps_its_count_of_arrays() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

#[repr(C)]
struct Named { rgb: [u8; 3] }
#[repr(transparent)]
struct Plain { rgb: [u8; 3] }

fn plain(xs: &[Named]) -> usize {
    let ys = &*xs.coerce_ref<[Plain]>();
    ys.len()
}
fn named(xs: &[Plain]) -> usize {
    let ys = &*xs.coerce_ref<[Named]>();
    ys.len()
}
fn main() -> u32 {
    let a = [Named { rgb: [1, 2, 3] }, Named { rgb: [4, 5, 6] }];
    if plain(&a[..]) != 2 { return 1; }
    let b = [Plain { rgb: [1, 2, 3] }, Plain { rgb: [4, 5, 6] }];
    if named(&b[..]) != 2 { return 2; }
    42
}
"#,
    );
}

#[test]
fn a_regrouped_slice_counts_by_bytes_or_by_parts() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

fn bytes(s: &[[u8; 3]]) -> usize needs(@(s.len() * 3 <= usize::MAX)) {
    let f = &*s.coerce_ref<[u8]>();
    f.len()
}
fn units(s: &[[(); 3]]) -> usize needs(@(s.len() * 3 <= usize::MAX)) {
    let f = &*s.coerce_ref<[()]>();
    f.len()
}
fn empty(s: &[[[u32; 0]; 3]]) -> usize needs(@(s.len() * 3 <= usize::MAX)) {
    let f = &*s.coerce_ref<[[u32; 0]]>();
    f.len()
}
fn triples(s: &[u8]) -> usize needs(@(s.len() % 3 === 0)) {
    let f = &*s.coerce_ref<[[u8; 3]]>();
    f.len()
}
fn main() -> u32 {
    let a = [[1u8, 2, 3], [4, 5, 6]];
    if bytes(&a[..]) != 6 { return 1; }
    let z = [[(); 3]; 4];
    if units(&z[..]) != 12 { return 2; }
    let e: [u32; 0] = [];
    let n: [[[u32; 0]; 3]; 2] = [[e; 3]; 2];
    if empty(&n[..]) != 6 { return 3; }
    let w = [0u8; 6];
    if triples(&w[..]) != 2 { return 4; }
    42
}
"#,
    );
}
