//! The obligations of a byte derive are checked even for an unused type.
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

use runs::refused;
use workspace::Workspace;

fn span(test: &str) -> String {
    format!(
        "use foundation::mem::{{IntoBytes, TryFromBytes}};
        #[repr(C)]
        #[derive(Copy, TryFromBytes, IntoBytes)]
        struct Span {{
            lo: u32,
            hi: u32,
            #[check({test})]
            ordered: @(lo <= hi),
        }}
        fn main() {{}}"
    )
}

fn accepted(src: &str) {
    let w = Workspace::new();
    w.write("main.prvb", src);
    let output = w.run(&["check", "main.prvb"]);
    assert!(
        output.status.success(),
        "{src}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_field_test_is_equivalent_in_both_directions() {
    accepted(&span("lo <= hi"));
    accepted(&span("hi >= lo"));
    // Equality distinguishes strict from weak order. An always-true
    // check fails the other direction.
    for test in ["lo < hi", "true"] {
        refused(&span(test), "P0297", "`ordered`");
    }
    refused(&span("hi"), "P0297", "boolean");
}

#[test]
fn the_next_test_can_rely_on_the_previous_proof() {
    accepted(
        "use foundation::mem::TryFromBytes;
        #[repr(C)]
        #[derive(TryFromBytes)]
        struct Entry {
            n: u8,
            a: [u8; 4],
            #[check(n < 4)]
            h: @(n < 4),
            #[check(a[n as usize] == 0)]
            z: @(a[n as usize] === 0),
        }
        fn main() {}",
    );
}

#[test]
fn implicit_try_from_bytes_is_available_to_generic_code() {
    runs::runs(
        "use foundation::mem::{FromBytes, IntoBytes, TryFromBytes};
         #[repr(C)]
         #[derive(FromBytes, IntoBytes)]
         struct Header { kind: [u8; 2], len: [u8; 2], id: u32 }
         fn read<T: TryFromBytes + IntoBytes>(value: T) -> T { value }
         fn main() -> u32 { read(Header { kind: [0; 2], len: [0; 2], id: 42 }).id }",
    );
}

#[test]
fn fits_uses_the_count_limit_and_stride_of_the_original_type() {
    accepted(
        "use foundation::logical::{Nat, Snap};
         use foundation::mem::{fits, layout_size, value_size};
         #[repr(transparent)]
         struct Path { text: str }
         #[repr(transparent)]
         struct Values<T> { xs: [T] }
         logic fn sized<T>(x: Snap<T>) -> @(fits<T>(value_size<T>(x))) { _ }
         logic fn text(x: Snap<str>) -> @(fits<str>(value_size<str>(x))) { _ }
         logic fn path(x: Snap<Path>) -> @(fits<Path>(value_size<Path>(x))) { _ }
         logic fn slice<T>(x: Snap<[T]>, h: @(0 < layout_size<T>())) -> @(
             fits<[T]>(value_size<[T]>(x))
         ) { h }
         logic fn wrapper<T>(x: Snap<Values<T>>, h: @(0 < layout_size<T>())) -> @(
             fits<Values<T>>(value_size<Values<T>>(x))
         ) { h }
         logic fn divisible() -> @(fits<[u32]>(12)) { _ }
         logic fn limit(n: Nat, h: @(n <= usize::MAX)) -> @(fits<str>(n)) { h }
         fn main() {}",
    );
    for fact in [
        "fits<[u32]>(13)",
        "fits<[()]>(0)",
        "fits<[u8]>(18446744073709551616)",
        "fits<str>(18446744073709551616)",
        "fits<u32>(3)",
    ] {
        refused(
            &format!(
                "use foundation::mem::fits;
                 logic fn bad() -> @({fact}) {{ _ }}
                 fn main() {{}}"
            ),
            "P0312",
            "",
        );
    }
}

#[test]
fn a_byte_bound_on_an_ordinary_parameter_still_requires_a_sized_argument() {
    for call in ["raw<str>(&s)", "raw(&s)"] {
        refused(
            &format!(
                "use foundation::mem::IntoBytes;
                 fn raw<T: IntoBytes>(_v: &T) {{}}
                 fn bad(s: &str) {{ {call}; }}
                 fn main() {{}}"
            ),
            "P0263",
            "unsized",
        );
    }
}

#[test]
fn indexing_a_borrowed_slice_does_not_require_a_sized_receiver() {
    accepted(
        "fn update(bytes: &mut [u8]) {
             if bytes.len() > 0 {
                 let x = bytes[0];
                 bytes[0] = x;
             }
         }
         fn main() {}",
    );
}

#[test]
fn writers_use_the_declared_parts_and_tags() {
    accepted(
        "use foundation::logical::{append, List, Snap};
         use foundation::mem::IntoBytes;
         #[repr(C)]
         #[derive(IntoBytes)]
         struct Word { lo: u8, hi: u8 }
         #[repr(i8)]
         #[derive(IntoBytes)]
         enum Code { Cold = -2, Warm, Hot = 0x1f }
         logic fn octet(x: Snap<u8>) -> @(u8::bytes(x) === List::Cons(x, List::Nil)) {
             let step = prove!(u8::bytes(x) === unfold!(u8::bytes(x)));
             _
         }
         logic fn parts(x: Snap<Word>) -> @(Word::bytes(x) === append(u8::bytes(x.lo), u8::bytes(x.hi))) {
             let step = prove!(Word::bytes(x) === unfold!(Word::bytes(x)));
             _
         }
         fn main() {}",
    );
    refused(
        "use foundation::logical::{List, Snap};
         use foundation::mem::IntoBytes;
         logic fn opaque(x: Snap<u8>) -> @(u8::bytes(x) === List::Cons(x, List::Nil)) { _ }
         fn main() {}",
        "P0312",
        "",
    );
}

#[test]
fn primitive_paths_select_the_same_writer_as_qualified_calls() {
    accepted(
        "use foundation::logical::Snap;
         use foundation::mem::IntoBytes;
         logic fn flag(x: Snap<bool>) -> @(bool::bytes(x) === <bool as IntoBytes>::bytes(x)) { _ }
         logic fn letter(x: Snap<char>) -> @(char::bytes(x) === <char as IntoBytes>::bytes(x)) { _ }
         logic fn text(x: Snap<str>) -> @(str::bytes(x) === <str as IntoBytes>::bytes(x)) { _ }
         fn main() {}",
    );
}

#[test]
fn a_law_can_require_the_receivers_own_byte_count() {
    let source = "use foundation::logical::Nat;
         use foundation::mem::fits;
         trait Single {
             logic fn exact(n: Nat, f: @(fits<Self>(n))) -> @(n === 1);
         }
         impl Single for u8 {
             logic fn exact(n: Nat, f: @(fits<u8>(n))) -> @(n === 1) { f }
         }
         logic fn size<T: Single>(n: Nat, f: @(fits<T>(n))) -> @(n === 1) { T::exact(n, f) }
         logic fn invoke(n: Nat, q: @(n === 1)) -> @(n === 1) { size<u8>(n, q) }
         fn item<T: Single>(n: usize) -> (x: usize)
             needs(f: @(fits<T>(n)))
             gives(@(x === 1))
         {
             let _h = T::exact(n, f);
             n
         }
         fn main() -> u32 {
             if item<u8>(1) == 1 { 42 } else { 0 }
         }";
    accepted(source);
    refused(
        &source.replace("item<u8>(1)", "item<u8>(0)"),
        "P0312",
        "condition required",
    );
}

#[test]
fn a_slice_contract_uses_the_elements_size_limit() {
    accepted(
        "use foundation::mem::layout_fits;
         trait Region {
             fn test(b: &[u8]) -> (ok: bool)
                 gives(@(layout_fits<Self>() ==> (ok <==> b.len() === 0)));
         }
         impl<T> Region for [T] {
             fn test(b: &[u8]) -> (ok: bool)
                 gives(@(layout_fits<[T]>() ==> (ok <==> b.len() === 0)))
             {
                 b.len() == 0
             }
         }
         fn main() {}",
    );
}
