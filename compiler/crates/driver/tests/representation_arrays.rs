//! RFC 0187 keeps a fixed array intact when it is a field of a record.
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
        let b = &a.coerce_ref<Wire>();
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
