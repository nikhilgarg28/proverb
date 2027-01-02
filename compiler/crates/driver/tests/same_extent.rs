//! A slot has the size and the alignment of its payload, for a type that is
//! not known (`partial.slot.layout`, RFC 0216), and so do records, unions and arrays
//! of slots (`crates/elab/src/from_typed/layouts.rs`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const TYPES: &str = "
use foundation::mem::{align_of, layout_align, layout_fits, layout_size, size_of};
use std::heap::Slot;

#[repr(C)]
struct Mixed<T, U> { a: T, b: u8, c: U }
#[repr(C)]
struct MixedSlots<T, U> { a: Slot<T>, b: Slot<u8>, c: Slot<U> }
#[repr(C)]
struct Outer<T, U> { head: u16, inner: Mixed<T, U>, last: [T; 3] }
#[repr(C)]
struct OuterSlots<T, U> { head: Slot<u16>, inner: MixedSlots<T, U>, last: [Slot<T>; 3] }
";

#[test]
fn slots_and_what_is_made_of_them_have_the_extent_of_their_payloads() {
    runs(&format!(
        "{TYPES}{}",
        r#"
logic fn slot<T: ?Discard + ?Send>() -> @(
    layout_size<Slot<T>>() === layout_size<T>() && layout_align<Slot<T>>() === layout_align<T>()
) { _ }
logic fn slot_fits<T: ?Discard + ?Send>() -> @(layout_fits<Slot<T>>() ==> layout_fits<T>()) { _ }
logic fn fits_slot<T: ?Discard + ?Send>() -> @(layout_fits<T>() ==> layout_fits<Slot<T>>()) { _ }
logic fn twice<T>() -> @(layout_size<Slot<Slot<T>>>() === layout_size<T>()) { _ }

logic fn array<T, const N: usize>() -> @(
    layout_size<[Slot<T>; N]>() === layout_size<[T; N]>()
        && layout_align<[Slot<T>; N]>() === layout_align<[T; N]>()
) { _ }
logic fn array_fits<T, const N: usize>() -> @(layout_fits<[Slot<T>; N]>() ==> layout_fits<[T; N]>()) { _ }

logic fn mixed<T, U>() -> @(
    layout_size<MixedSlots<T, U>>() === layout_size<Mixed<T, U>>()
        && layout_align<MixedSlots<T, U>>() === layout_align<Mixed<T, U>>()
) { _ }
logic fn outer<T, U>() -> @(
    layout_size<OuterSlots<T, U>>() === layout_size<Outer<T, U>>()
        && layout_align<OuterSlots<T, U>>() === layout_align<Outer<T, U>>()
) { _ }
logic fn outer_fits<T, U>() -> @(layout_fits<Outer<T, U>>() ==> layout_fits<OuterSlots<T, U>>()) { _ }

// with what a caller knows of the payload
logic fn bounded<T>(small: @(layout_size<T>() <= 8)) -> @(layout_size<Slot<T>>() < 9) { _ }

fn same<T, U>() -> bool {
    size_of<OuterSlots<T, U>>() == size_of<Outer<T, U>>()
        && align_of<OuterSlots<T, U>>() == align_of<Outer<T, U>>()
}

fn main() -> u32 {
    if !same<u8, u64>() || !same<u64, u8>() || !same<(), u32>() || !same<Option<u16>, ()>() {
        return 1;
    }
    if size_of<OuterSlots<u8, u32>>() != 16 { return 2; }
    42
}
"#
    ));
}

#[test]
fn other_layouts_are_not_said_to_agree() {
    for claim in [
        // another payload, count or measure
        "layout_size<Slot<T>>() === layout_size<U>()",
        "layout_size<[Slot<T>; 3]>() === layout_size<[T; 4]>()",
        "layout_size<Slot<T>>() === layout_align<T>()",
        // the fields the other way round
        "layout_size<MixedSlots<T, U>>() === layout_size<Mixed<U, T>>()",
        // `None` is the null pointer only where the payload is a pointer
        "layout_size<Option<Slot<T>>>() === layout_size<Option<T>>()",
        // nothing says that the payload fits
        "layout_fits<Slot<T>>()",
        "layout_fits<U>() ==> layout_fits<Slot<T>>()",
        "layout_fits<Slot<T>>() ==> layout_fits<[T; 2]>()",
    ] {
        refused(
            &format!("{TYPES}logic fn bad<T, U>() -> @({claim}) {{ _ }}\nfn main() {{}}"),
            "P0312",
            "",
        );
    }
}
