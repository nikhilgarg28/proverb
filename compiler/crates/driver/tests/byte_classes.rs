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
fn a_private_signature_cannot_hide_a_handwritten_byte_class() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        include_str!("../../../../litmus/bytes-class/written-by-hand.reject.prvb"),
    );
    let out = w.run(&["check", "main.prvb"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{stderr}");
    assert!(
        stderr.contains("P0105") && stderr.contains("P0223"),
        "{stderr}"
    );

    // Name resolution alone still rejects the program if the only
    // error is visibility, even when its types are correct.
    w.write(
        "main.prvb",
        "struct Hidden {} pub fn read(x: Hidden) -> Hidden { x } fn main() {}",
    );
    let out = w.run(&["check", "main.prvb"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains("P0105"),
        "{stderr}"
    );
}

#[test]
fn a_field_test_is_equivalent_in_both_directions() {
    accepted(&span("lo <= hi"));
    accepted(&span("hi >= lo"));
    // Equality distinguishes strict from weak order. An always-true
    // check fails the other direction.
    for test in ["lo < hi", "true"] {
        refused(&span(test), "P0341", "`ordered`");
    }
    refused(&span("hi"), "P0341", "boolean");
}

#[test]
fn the_next_test_can_rely_on_the_previous_proof() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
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
        fn example(unused: u8) {}
        fn main() { example(0); }",
    );
    let output = w.run(&["check", "main.prvb"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    // The first check and its logical condition do not use a. Only
    // the parameter written by the user should trigger this warning.
    assert_eq!(stderr.matches("W0002").count(), 1, "{stderr}");
    assert!(stderr.contains("`unused`"), "{stderr}");
}

#[test]
fn a_chain_of_indexed_guards_keeps_the_bound_in_scope() {
    // Opening the third condition also opens the proposition of z.
    // Its two indices still have the bound supplied by h.
    let program = r#"use foundation::mem::TryFromBytes;
#[repr(C)]
#[derive(TryFromBytes)]
struct Entry {
    n: u8,
    a: [[i8; 4]; 4],
    #[check(n < 4)]
    h: @(n < 4),
    #[check(a[n as usize][n as usize] == 0)]
    z: @(a[n as usize][n as usize] === 0),
    #[check(n < 3)]
    small: @(n < 3),
}
fn main() {}"#;
    accepted(program);
    let wrong = program.replace("] == 0)", "] == 1)");
    refused(&wrong, "P0341", "`z`");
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
fn reader_uniqueness_follows_the_elements_layout_through_a_supertrait() {
    let program = r#"use foundation::logical::{List, Snap};
use foundation::mem::{FromBytes, TryFromBytes, layout_fits, reads_one};

logic fn same<T: FromBytes>(
    b: List<Snap<u8>>, x: Snap<[T]>, y: Snap<[T]>,
    p: @(<[T] as TryFromBytes>::reads(b, x)), q: @(<[T] as TryFromBytes>::reads(b, y)),
    f: @(layout_fits<[T]>())
) -> @(x === y) {
    reads_one<[T]>(b, x, y, p, q, f)
}
fn main() {}"#;
    accepted(program);
    let missing = program
        .replace(",\n    f: @(layout_fits<[T]>())", "")
        .replace("q, f)", "q, _)");
    refused(&missing, "P0312", "proves");
}

#[test]
fn read_write_laws_keep_the_slice_stride_and_the_supertrait() {
    let program = r#"use foundation::logical::{List, Snap};
use foundation::mem::{
    IntoBytes, TryFromBytes, FromBytes, layout_fits, layout_size, reads_bytes, bytes_read, there_and_back,
};

logic fn back<A: ?Discard + IntoBytes + TryFromBytes, B: IntoBytes + FromBytes>(
    x: Snap<A>, y: Snap<B>, z: Snap<A>,
    r: @(B::reads(A::bytes(x), y)), q: @(A::reads(B::bytes(y), z)), f: @(layout_fits<A>())
) -> @(z === x) {
    there_and_back<A, B>(x, y, z, r, q, f)
}

logic fn write<T: IntoBytes + TryFromBytes>(x: Snap<[T]>, h: @(0 < layout_size<T>())) -> @(
    <[T] as TryFromBytes>::reads(<[T] as IntoBytes>::bytes(x), x)
) {
    reads_bytes<[T]>(x, _)
}

logic fn read<T: IntoBytes + FromBytes>(
    b: List<Snap<u8>>, x: Snap<[T]>, r: @(<[T] as TryFromBytes>::reads(b, x))
) -> @(<[T] as IntoBytes>::bytes(x) === b) {
    bytes_read<[T]>(b, x, r)
}
fn main() {}"#;
    accepted(program);
    let missing = program.replace(", h: @(0 < layout_size<T>())", "");
    refused(&missing, "P0312", "proves");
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
    for call in ["raw<str>(&s)", "raw(&s)", "raw<str>(s)"] {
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
         logic fn writer<T: IntoBytes>(x: Snap<T>) -> @(T::bytes(x) === <T as IntoBytes>::bytes(x)) { _ }
         logic fn text(x: Snap<str>) -> foundation::logical::List<Snap<u8>> { <str as IntoBytes>::bytes(x) }
         fn main() {}",
    );
}

// text.bytes adds an inherent method. Under mod.method.clash even a
// call in logic selects it, so the logical writer needs a trait path.
#[test]
fn text_byte_view_takes_precedence_over_the_logical_writer() {
    refused(
        "use foundation::logical::Snap;
         use foundation::mem::IntoBytes;
         logic fn text(x: Snap<str>) -> @(str::bytes(x) === <str as IntoBytes>::bytes(x)) { _ }
         fn main() {}",
        "P0230",
        "logical code cannot call a runtime function",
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

#[test]
fn text_checks_each_boundary_and_rejects_a_partial_character() {
    use std::fmt::Write;
    let mut source = String::from("use foundation::mem::TryFromBytes;\nfn main() -> u32 {\n");
    for (i, input) in [
        "",
        "00",
        "7f",
        "c280",
        "dfbf",
        "e0a080",
        "ed9fbf",
        "ee8080",
        "efbfbf",
        "f0908080",
        "f48fbfbf",
        "61c280e0a080f09080802e",
        "80",
        "c0af",
        "c1bf",
        "e09fbf",
        "eda080",
        "edbfbf",
        "f08fbfbf",
        "f4908080",
        "f5808080",
        "ff",
        "e1",
        "e180",
        "f18080",
        "c200",
        "61c2",
        "61c28080",
    ]
    .iter()
    .enumerate()
    {
        let bytes: Vec<_> = (0..input.len())
            .step_by(2)
            .map(|j| u8::from_str_radix(&input[j..j + 2], 16).unwrap())
            .collect();
        let fail = if std::str::from_utf8(&bytes).is_ok() {
            "!"
        } else {
            ""
        };
        let n = bytes.len();
        writeln!(source, "let data{i}: [u8; {n}] = {bytes:?};").unwrap();
        writeln!(
            source,
            "if {fail}str::check(&data{i}[..]) {{ return {}; }}",
            i + 1
        )
        .unwrap();
    }
    source.push_str("42\n}");
    runs::runs(&source);
}

#[test]
fn readers_check_element_count_width_and_values() {
    runs::runs(
        "use foundation::mem::TryFromBytes;
         fn main() -> u32 {
             let empty: [u8; 0] = [];
             let yes = [0u8, 1, 0, 1];
             let no = [1u8, 0, 2, 1];
             let bad = [255u8];
             if !<() as TryFromBytes>::check(&empty[..]) { return 1; }
             if <[()] as TryFromBytes>::check(&empty[..]) { return 2; }
             if !<[(); 3] as TryFromBytes>::check(&empty[..]) { return 3; }
             if !<[bool; 0] as TryFromBytes>::check(&empty[..]) { return 4; }
             if !<[bool] as TryFromBytes>::check(&empty[..]) { return 5; }
             if !<[bool; 4] as TryFromBytes>::check(&yes[..]) { return 6; }
             if <[bool; 4] as TryFromBytes>::check(&no[..]) { return 7; }
             if <[bool; 3] as TryFromBytes>::check(&yes[..]) { return 8; }
             if <[bool; 5] as TryFromBytes>::check(&yes[..]) { return 9; }
             if !<[bool] as TryFromBytes>::check(&yes[..]) { return 10; }
             if <[bool] as TryFromBytes>::check(&no[..]) { return 11; }
             if !<[u16] as TryFromBytes>::check(&no[..]) { return 12; }
             if <[u16] as TryFromBytes>::check(&bad[..]) { return 13; }
             if bool::check(&bad[..]) { return 14; }
             if !f32::check(&no[..]) { return 15; }
             if f64::check(&no[..]) { return 16; }
             42
         }",
    );
}

#[test]
fn character_limits_use_the_native_digit_order() {
    use std::fmt::Write;
    let mut source = String::from("use foundation::mem::TryFromBytes;\nfn main() -> u32 {\n");
    for (i, value) in [
        0u32,
        0x41,
        0xd7ff,
        0xd800,
        0xdfff,
        0xe000,
        0x10ffff,
        0x110000,
        u32::MAX,
    ]
    .into_iter()
    .enumerate()
    {
        let bytes = value.to_ne_bytes();
        let fail = if char::from_u32(value).is_some() {
            "!"
        } else {
            ""
        };
        writeln!(source, "let data{i}: [u8; 4] = {bytes:?};").unwrap();
        writeln!(
            source,
            "if {fail}char::check(&data{i}[..]) {{ return {}; }}",
            i + 1
        )
        .unwrap();
    }
    source.push_str("42\n}");
    runs::runs(&source);
}

#[test]
fn record_readers_ignore_padding_but_test_empty_fields() {
    runs::runs(
        "use foundation::mem::{TryFromBytes, FromBytes};
         #[repr(C)]
         #[derive(FromBytes)]
         struct Gap { a: u8, b: u32 }
         #[repr(C)]
         #[derive(FromBytes)]
         struct WithUnit { a: u8, unit: () }
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Guard { #[check(false)] h: @(1 === 2) }
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Outer { x: u8, guard: Guard }
         #[repr(transparent)]
         #[derive(TryFromBytes)]
         struct Run { guard: Guard, bytes: [u8] }
         fn main() -> u32 {
             let none: [u8; 0] = [];
             let one = [1u8];
             let padded = [1u8, 255, 255, 255, 2, 0, 0, 0];
             if !Gap::check(&padded[..]) || Gap::check(&one[..]) { return 1; }
             if !WithUnit::check(&one[..]) || WithUnit::check(&none[..]) { return 2; }
             if Guard::check(&none[..]) || Outer::check(&one[..]) { return 3; }
             if Run::check(&one[..]) { return 4; }
             42
         }",
    );
}

#[test]
fn each_field_can_reject_an_eight_byte_record() {
    use std::fmt::Write;
    let mut source = String::from(
        "use foundation::mem::TryFromBytes;
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Flags {
             a: bool, b: bool, c: bool, d: bool, e: bool, f: bool, g: bool, h: bool,
         }
         fn main() -> u32 {
             let all = [1u8, 0, 1, 0, 1, 0, 1, 0];
             if !Flags::check(&all[..]) { return 1; }
         ",
    );
    for i in 0..8 {
        let mut bytes = [1u8; 8];
        bytes[i] = 2;
        writeln!(
            source,
            "let v{i}: [u8; 8] = {bytes:?}; if Flags::check(&v{i}[..]) {{ return {}; }}",
            i + 2
        )
        .unwrap();
    }
    source.push_str("42\n}");
    runs::runs(&source);
}

#[test]
fn a_transparent_reader_takes_all_the_bytes_of_its_tail() {
    runs::runs(
        "use foundation::mem::{TryFromBytes, FromBytes};
         #[repr(transparent)]
         #[derive(TryFromBytes)]
         struct Wrap<T: TryFromBytes> { x: T }
         #[repr(transparent)]
         #[derive(FromBytes)]
         struct Values<T: FromBytes> { xs: [T] }
         #[repr(transparent)]
         #[derive(TryFromBytes)]
         struct Path { text: str }
         fn main() -> u32 {
             let one = [1u8];
             let two = [195u8, 169];
             let no = [255u8];
             if !Wrap<bool>::check(&one[..]) || Wrap<bool>::check(&no[..]) { return 1; }
             if Values<u16>::check(&one[..]) || !Values<u16>::check(&two[..]) { return 2; }
             if !Path::check(&two[..]) || Path::check(&no[..]) { return 3; }
             42
         }",
    );
}

#[test]
fn a_signed_tag_is_read_at_its_declared_width() {
    use std::fmt::Write;
    let mut source = String::from(
        "use foundation::mem::{IntoBytes, TryFromBytes};
         #[repr(isize)]
         #[derive(IntoBytes, TryFromBytes)]
         enum Code { Cold = -2, Warm, Hot = 0x1f }
         fn read(n: isize) -> Code needs(@(-2 <= n && n <= -1 || n === 31)) {
             n.transmute()
         }
         fn main() -> u32 {
             let short = [255u8];
             if Code::check(&short[..]) { return 1; }\n",
    );
    for (i, n) in [-2isize, -1, 31, 0, 1, 2, 254, 255, 0x1f00]
        .into_iter()
        .enumerate()
    {
        let bytes = n.to_ne_bytes();
        let width = bytes.len();
        let fail = if matches!(n, -2 | -1 | 31) { "!" } else { "" };
        writeln!(source, "let data{i}: [u8; {width}] = {bytes:?};").unwrap();
        writeln!(
            source,
            "if {fail}Code::check(&data{i}[..]) {{ return {}; }}",
            i + 2
        )
        .unwrap();
    }
    source.push_str("match read(-1) { Code::Warm => 42, _ => 1 }\n}");
    runs::runs(&source);
}

#[test]
fn a_written_test_cannot_use_an_offset_reserved_for_the_derive() {
    refused(
        "use foundation::mem::TryFromBytes;
         #[repr(C)]
         struct Empty { x: () }
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Test { #[check(offset_of!(Empty, x) == 0)] h: @(0 === 0) }
         fn main() {}",
        "P0341",
        "has no known offset",
    );
}

#[test]
fn a_generic_reader_uses_instantiated_offsets_and_sizes() {
    runs::runs(
        "use foundation::mem::{TryFromBytes, FromBytes};
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Message<T: TryFromBytes> { tag: u8, payload: T, end: u16 }
         #[repr(C)]
         #[derive(FromBytes)]
         struct Parts<T: FromBytes> { a: u8, b: T }
         fn main() -> u32 {
             let bad = [1u8, 2, 0, 0];
             let good = [1u8, 1, 0, 0];
             let padded = [1u8, 255, 255, 255, 0, 0, 0, 0, 1, 0, 255, 255];
             if Message<bool>::check(&bad[..]) || !Message<bool>::check(&good[..]) { return 1; }
             if Message<u32>::check(&good[..]) || !Message<u32>::check(&padded[..]) { return 2; }
             if Parts<u16>::check(&padded[..]) || !Parts<u16>::check(&bad[..]) { return 3; }
             42
         }",
    );
}

#[test]
fn the_reader_proves_bounds_only_in_generated_code() {
    accepted(
        "use foundation::mem::FromBytes;
         #[repr(C)]
         #[derive(FromBytes)]
         struct Fields<T: FromBytes> { first: u8, second: u32, mid: T, end: u16 }
         fn main() {}",
    );
    refused(
        "use foundation::mem::{layout_size, layout_fits};
         #[repr(C)]
         struct Fields<T> { first: u8, mid: T, end: u16 }
         logic fn inside<T>(fits: @(layout_fits<Fields<T>>())) -> @(
             layout_fits<T>() && offset_of!(Fields<T>, mid) + layout_size<T>() <= layout_size<Fields<T>>()
         ) { _ }
         fn main() {}",
        "P0312",
        "no fact",
    );
}

#[test]
fn a_tag_proof_uses_the_parameters_of_the_reader() {
    let source = "use foundation::mem::{IntoBytes, TryFromBytes, FromBytes};
        #[repr(u8)]
        #[derive(TryFromBytes)]
        enum Token<T: FromBytes> { Start, End(()) }
        fn read(n: u8) -> Token<u32> needs(@(n < 2)) { n.transmute() }
        fn main() {}";
    accepted(source);
    refused(&source.replace("n < 2", "n < 3"), "P0312", "cannot prove");
}

#[test]
fn a_numeric_tag_requires_every_zero_byte_field_to_accept_all_bytes() {
    let source = "use foundation::mem::{IntoBytes, TryFromBytes, FromBytes};
        #[repr(C)]
        #[derive(FromBytes)]
        struct Empty {}
        #[repr(u8)]
        #[derive(TryFromBytes)]
        enum Tag { None, A(()), B(Empty), C([u32; 0]) }
        fn read(n: u8) -> Tag needs(@(n < 4)) { n.transmute() }
        fn main() {}";
    accepted(source);
    let restricted = source
        .replace("TryFromBytes, FromBytes", "TryFromBytes")
        .replace("derive(FromBytes)", "derive(TryFromBytes)");
    refused(&restricted, "P0312", "cannot prove");
    refused(
        include_str!("../../../../litmus/bytes-class/guard-in-a-variant.reject.prvb"),
        "P0312",
        "cannot prove",
    );
}

#[test]
fn a_tag_selects_the_payload_including_a_zero_byte_guard() {
    runs::runs(
        "use foundation::mem::TryFromBytes;
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Guard { #[check(false)] h: @(1 === 2) }
         #[repr(u8)]
         #[derive(TryFromBytes)]
         enum Gate { Open, Blocked(Guard) }
         #[repr(C, u8)]
         #[derive(TryFromBytes)]
         enum Shape { Empty, Line(u32), Mark(bool) }
         fn main() -> u32 {
             let open = [0u8];
             let blocked = [1u8];
             if !Gate::check(&open[..]) || Gate::check(&blocked[..]) { return 1; }
             let empty = [0u8, 255, 255, 255, 255, 255, 255, 255];
             let line = [1u8, 255, 255, 255, 255, 255, 255, 255];
             let good = [2u8, 255, 255, 255, 1, 255, 255, 255];
             let bad = [2u8, 1, 1, 1, 255, 0, 0, 0];
             let gap = [3u8, 0, 0, 0, 1, 0, 0, 0];
             if !Shape::check(&empty[..]) || !Shape::check(&line[..]) { return 2; }
             if !Shape::check(&good[..]) || Shape::check(&bad[..]) || Shape::check(&gap[..]) { return 3; }
             42
         }",
    );
}

#[test]
fn a_payload_starts_after_its_tag_and_rounds_each_field() {
    runs::runs(
        "use foundation::mem::TryFromBytes;
         #[repr(C, u8)]
         #[derive(TryFromBytes)]
         enum Shape { Empty, Box(u8, u16, bool) }
         #[repr(C, u64)]
         #[derive(TryFromBytes)]
         enum Wide { Mark(bool) }
         fn main() -> u32 {
             let good = [1u8, 255, 255, 255, 255, 255, 1, 255];
             let bad = [1u8, 1, 1, 1, 1, 1, 255, 1];
             if !Shape::check(&good[..]) || Shape::check(&bad[..]) { return 1; }
             let valid = [0u8, 0, 0, 0, 0, 0, 0, 0, 1, 255, 255, 255, 255, 255, 255, 255];
             let invalid = [0u8, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0];
             let n = foundation::mem::size_of<Wide>();
             if !Wide::check(&valid[..n]) || Wide::check(&invalid[..n]) { return 2; }
             42
         }",
    );
}

#[test]
fn repeated_generic_fields_have_distinct_extents() {
    runs::runs(
        "use foundation::mem::{TryFromBytes, FromBytes};
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Three<T: TryFromBytes> { a: T, b: T, c: T }
         #[repr(C)]
         #[derive(FromBytes)]
         struct Pair<T: FromBytes> { first: T, second: T }
         fn main() -> u32 {
             let good = [1u8, 0, 1];
             let middle = [1u8, 2, 0];
             let last = [1u8, 0, 255];
             let empty: [u8; 0] = [];
             let words = [0u8, 1, 0, 2];
             if !Three<bool>::check(&good[..]) { return 1; }
             if Three<bool>::check(&middle[..]) || Three<bool>::check(&last[..]) { return 2; }
             if Pair<u16>::check(&good[..]) || !Pair<u16>::check(&words[..]) { return 3; }
             if !Pair<()>::check(&empty[..]) { return 4; }
             42
         }",
    );
}

#[test]
fn record_checks_read_values_and_stop_before_an_invalid_index() {
    // The same byte repeated four times gives the same word in both
    // byte orders. An invalid index must not reach the second guard.
    runs::runs(
        "use foundation::mem::TryFromBytes;
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Span {
             lo: u32, hi: u32,
             #[check(lo <= hi)] ordered: @(lo <= hi),
         }
         #[repr(C)]
         #[derive(TryFromBytes)]
         struct Entry {
             n: u8, a: [u8; 4],
             #[check(n < 4)] h: @(n < 4),
             #[check(a[n as usize] == 0)] z: @(a[n as usize] === 0),
         }
         fn main() -> u32 {
             let ordered = [0xffu8, 1,1,1,1, 2,2,2,2];
             let reversed = [2u8,2,2,2, 1,1,1,1];
             let equal = [9u8; 8];
             if !Span::check(&ordered[1..]) || !Span::check(&equal[..]) { return 1; }
             if Span::check(&reversed[..]) || Span::check(&ordered[..]) { return 2; }
             let end = [3u8, 1,2,3,0];
             let nonzero = [2u8, 1,2,3,0];
             let past = [4u8, 0,0,0,0];
             let far = [255u8, 0,0,0,0];
             if !Entry::check(&end[..]) || Entry::check(&nonzero[..]) { return 3; }
             if Entry::check(&past[..]) || Entry::check(&far[..]) { return 4; }
             42
         }",
    );
}

#[test]
fn float_bytes_depend_on_the_snapshot_including_the_nan_payload() {
    for ty in ["f32", "f64"] {
        let law = |premise: &str| {
            format!(
                "use foundation::mem::IntoBytes;
             fn same(a: {ty}, b: {ty}) needs(@({premise})) {{
                 prove!({ty}::bytes(snap!(a)) === {ty}::bytes(snap!(b)));
             }}
             fn main() {{}}"
            )
        };
        accepted(&law("snap!(a) === snap!(b)"));
        refused(&law("a === b"), "P0312", "cannot prove");
    }
}

#[test]
fn consuming_a_word_as_float_preserves_its_nan_payload() {
    runs::runs(
        "use foundation::mem::{IntoBytes, bytes_len, FromBytes};
         fn bits(x: u32) -> f32 {
             let _l = bytes_len<u32>(snap!(x));
             let _v = <f32 as FromBytes>::any(<u32 as IntoBytes>::bytes(snap!(x)), _);
             x.transmute<f32>()
         }
         fn main() -> u32 {
             let f = bits(2143294004);
             let _l = bytes_len<f32>(snap!(f));
             let _v = <u32 as FromBytes>::any(<f32 as IntoBytes>::bytes(snap!(f)), _);
             let n: u32 = f.transmute();
             if n == 2143294004 {42} else {1}
         }",
    );
}

#[test]
fn the_source_of_a_checked_read_may_be_unaligned() {
    runs::runs(
        "use foundation::mem::{read_field, part_size, part, IntoBytes, FromBytes, byte_slice};
         use foundation::logical::{len, List, Snap, subst, snapshots};
         fn read(b: &[u8]) -> u32 needs(@(5 <= b.len())) {
             let _e = byte_slice(snap!(b));
             let xs: List<Snap<u8>> = <[u8] as IntoBytes>::bytes(snap!(b));
             let _repr = prove!(snapshots(snap!(b)) === xs);
             let _length: @(len(xs) === b.len()) = subst(_repr, |q:List<Snap<u8>>|len(q) === b.len(), _);
             let _size = part_size(xs, 1, 4, _);
             let _valid = <u32 as FromBytes>::any(part(xs,1,4),_);
             read_field<u32>(&b, 1)
         }
         fn main() -> u32 {
             let bytes = [0xffu8, 1, 2, 2, 1];
             let n = read(&bytes[..]);
             if n == 0x01020201u32 { 42 } else { 1 }
         }",
    );
}

#[test]
fn a_conversion_needs_valid_bytes_equal_sizes_and_a_known_target() {
    for (call, code) in [
        ("2u8.transmute<bool>()", "P0312"),
        ("0u8.transmute<u16>()", "P0312"),
        ("0u8.transmute()", "P0201"),
    ] {
        refused(
            &format!("use foundation::mem::IntoBytes; fn main() {{ let _bad = {call}; }}"),
            code,
            "transmute",
        );
    }
}

#[test]
fn equal_sizes_and_alignments_survive_repetition() {
    accepted(
        "use foundation::mem::{layout_size,layout_align,same_array_size,array_size,layout_fits};

         logic fn same<T,U,const N:usize>(s:@(layout_size<T>()===layout_size<U>()),
            a:@(layout_align<T>()===layout_align<U>())) -> @(layout_size<[T;N]>()===layout_size<[U;N]>()) {
            same_array_size<T,U,N>(s,a)
         }
         logic fn extent<T,const N:usize>(f:@(layout_fits<[T;N]>())) -> @(layout_size<[T;N]>()===N*layout_size<T>()) {
            let _s=array_size<T,N>(f);
            _
         }
         fn main(){}",
    );
}

#[test]
fn numeric_bounds_prove_scalar_validity() {
    accepted(
        "use foundation::mem::IntoBytes;
         fn flag(x:u8) -> bool needs(@(x < 2)) { x.transmute() }
         fn letter(x:u32) -> char needs(@(x < 0xD800 || 0xE000 <= x && x < 0x110000)) { x.transmute() }
         fn main() {}",
    );
}

#[test]
fn tag_intervals_follow_the_numbers_including_gaps() {
    runs::runs(
        "use foundation::mem::{TryFromBytes, IntoBytes};
         #[repr(u8)]
         #[derive(TryFromBytes)]
         enum Color { Red, Green, Blue }
         #[repr(u8)]
         #[derive(TryFromBytes)]
         enum Kind { Ack = 4, Data = 1, Reset = 5 }
         fn color(n:u8) -> Color needs(@(n < 3)) { n.transmute() }
         fn kind(n:u8) -> Kind needs(@(n === 1 || 4 <= n && n <= 5)) { n.transmute() }
         fn main() -> u32 {
             let c = match color(1) { Color::Red => 1, Color::Green => 40, Color::Blue => 3 };
             match kind(5) { Kind::Ack => 1, Kind::Data => 0, Kind::Reset => if c == 40 {42} else {3} }
         }",
    );
}

#[test]
fn tag_intervals_use_the_sources_sign_and_implicit_bounds() {
    let source = "use foundation::mem::{TryFromBytes, IntoBytes};
        #[repr(i8)]
        #[derive(TryFromBytes)]
        enum Signed { A = -128, B, C = -1, D, E, F = 126, G }
        fn signed(n: i8) -> Signed
            needs(@(n <= -127 || -1 <= n && n <= 1 || 126 <= n))
        { n.transmute() }
        #[repr(u8)]
        #[derive(TryFromBytes)]
        enum Top { A = 254, B }
        fn top(n: u8) -> Top needs(@(254 <= n)) { n.transmute() }
        fn main() -> u32 {
            match signed(-1) {
                Signed::C => match top(255) { Top::A => 1, Top::B => 42 },
                _ => 2,
            }
        }";
    runs::runs(source);
    for (bound, wider) in [
        ("n <= -127", "n <= -126"),
        ("-1 <= n", "-2 <= n"),
        ("126 <= n", "125 <= n"),
        ("254 <= n", "253 <= n"),
    ] {
        refused(&source.replace(bound, wider), "P0312", "cannot prove");
    }
}

#[test]
fn validity_follows_from_bounds_and_extents() {
    accepted(
        "use foundation::mem::{IntoBytes, FromBytes, TryFromBytes, part, layout_size};
         use foundation::logical::Snap;
         fn to<A: IntoBytes, B: FromBytes>(a: A) -> B
             needs(@(layout_size<A>() === layout_size<B>())) { a.transmute() }
         fn array<T: FromBytes>(x: u32) -> [T; 2]
             needs(@(layout_size<[T; 2]>() === 4)) { x.transmute() }
         fn nested(x: u64) -> [[u8; 2]; 4] { x.transmute() }
         logic fn high(n: Snap<u32>) -> @(
            <u16 as TryFromBytes>::valid(part(<u32 as IntoBytes>::bytes(n), 2, 2))
         ) { _ }
         fn main() {}",
    );
    for program in [
        include_str!("../../../../litmus/transmute/generic-any-bytes.accept.prvb"),
        include_str!("../../../../litmus/transmute/packet.accept.prvb"),
        include_str!("../../../../litmus/transmute/two-bools-by-hand.accept.prvb"),
    ] {
        accepted(program);
    }
    for program in [
        include_str!("../../../../litmus/transmute/generic-some-bytes.reject.prvb"),
        include_str!("../../../../litmus/transmute/two-bools.reject.prvb"),
        include_str!("../../../../litmus/transmute/signed-to-bool.reject.prvb"),
    ] {
        refused(program, "P0312", "cannot prove");
    }
}

#[test]
fn integer_sums_use_the_build_targets_byte_order() {
    accepted(include_str!(
        "../../../../litmus/bytes-class/byte-order.accept.prvb"
    ));
    if cfg!(target_endian = "little") {
        refused(
            include_str!("../../../../litmus/bytes-class/byte-order-other.reject.prvb"),
            "P0312",
            "cannot prove",
        );
    }
}

#[test]
fn equal_width_numbers_preserve_bits_across_each_pair() {
    runs::runs(&numeric_conversions());
}

// Use the unsigned type of a width as the independent observation of
// every result. For a pair A, B the path is unsigned -> A -> B ->
// unsigned, so a float is never compared or converted numerically.
fn numeric_conversions() -> String {
    use std::fmt::Write as _;
    let mut source = String::from("use foundation::mem::IntoBytes;\n");
    let mut tests = Vec::new();
    for width in [8, 16, 32, 64, 128] {
        let unsigned = format!("u{width}");
        let mut types = vec![unsigned.clone(), format!("i{width}")];
        if width == 32 || width == 64 {
            types.push(format!("f{width}"));
        }
        if width == usize::BITS {
            types.extend(["usize".to_owned(), "isize".to_owned()]);
        }
        let sign = 1_u128 << (width - 1);
        let max = u128::MAX >> (128 - width);
        let mut words = vec![0, 1, sign - 1, sign, max];
        // Signed zero, infinities, finite extremes and quiet and
        // signaling NaNs with a nonzero payload, of both signs.
        if width == 32 || width == 64 {
            let exponent = if width == 32 {
                0x7f80_0000
            } else {
                0x7ff0_0000_0000_0000
            };
            let quiet = if width == 32 { 1 << 22 } else { 1 << 51 };
            for mask in [0, sign] {
                for word in [
                    exponent - 1,
                    exponent,
                    exponent | 0x1234,
                    exponent | quiet | 0x1234,
                ] {
                    words.push(mask | word);
                }
            }
        }
        writeln!(source, "fn check{width}(bits: {unsigned}) -> bool {{").unwrap();
        let mut checks = vec![];
        for a in &types {
            for b in &types {
                let n = checks.len();
                writeln!(
                    source,
                    "let a{n}: {a} = bits.transmute();
                    let b{n}: {b} = a{n}.transmute();
                    let c{n}: {unsigned} = b{n}.transmute();"
                )
                .unwrap();
                checks.push(format!("c{n} == bits"));
            }
        }
        writeln!(source, "{} }}", checks.join(" && ")).unwrap();
        tests.extend(
            words
                .into_iter()
                .map(|bits| format!("check{width}({bits}{unsigned})")),
        );
    }
    writeln!(
        source,
        "fn main() -> u32 {{ if {} {{ 42 }} else {{ 1 }} }}",
        tests.join(" && ")
    )
    .unwrap();
    source
}

#[test]
fn only_the_selected_variant_has_to_have_zero_fields() {
    accepted(include_str!(
        "../../../../litmus/transmute/zeroed.accept.prvb"
    ));
    accepted(include_str!(
        "../../../../litmus/transmute/zeroed-pointer.accept.prvb"
    ));
    refused(
        include_str!("../../../../litmus/transmute/zeroed-present-pointer.reject.prvb"),
        "P0341",
        "`p`",
    );
    refused(
        "use foundation::mem::Zeroable;
        #[repr(i16)] #[derive(Zeroable)] enum Missing { A = -1, B = 1 }
        fn main() {}",
        "P0341",
        "tag 0",
    );
    refused(
        "use foundation::mem::Zeroable;
        #[derive(Zeroable)] enum Unspecified { A, B }
        fn main() {}",
        "P0341",
        "integer representation",
    );
    runs::runs(
        r#"
use foundation::mem::{Zeroable, zeroed};

#[derive(Zeroable)]
struct Message {
    data: Option<Ptr<u8>>,
    bits: u64,
    live: bool,
    code: char,
}

#[repr(C, i16)]
#[derive(Zeroable)]
enum State {
    // Only the variant with tag 0 has to be Zeroable.
    Busy(Ptr<u8>) = -1,
    Idle(u32, Message),
    Other = 9,
}

#[derive(Zeroable)]
struct Pair<T: Zeroable>(T, i32);

fn main() -> u32 {
    let a: [Message; 3] = zeroed();
    let s: State = zeroed();
    let pair: Pair<u32> = zeroed();
    match s {
        State::Idle(n, m) => match m.data {
            None => if n == 0 && a[2].bits == 0 && m.bits == 0 && !m.live && m.code == '\0' && pair.0 == 0 && pair.1 == 0 {
                42
            } else { 1 },
            Some(_) => 2,
        },
        _ => 3,
    }
}
"#,
    );
}

#[test]
fn zero_must_establish_each_proof_before_construction() {
    refused(
        include_str!("../../../../litmus/transmute/zeroed-proof.reject.prvb"),
        "P0341",
        "`h`",
    );
    accepted(
        r#"
use foundation::mem::{Zeroable, zeroed};

#[derive(Zeroable)]
struct Empty { n: u32, h: @(n === 0) }

fn main() -> u32 {
    let x: Empty = zeroed();
    let _h: @(x.n === 0) = x.h;
    42
}
"#,
    );
}

#[test]
fn the_view_holds_the_original_place_until_release() {
    refused(
        include_str!("../../../../litmus/transmute/view-holds-the-place.reject.prvb"),
        "P0307",
        "held",
    );
    for source in [
        include_str!("../../../../litmus/transmute/view-mut-unchecked.reject.prvb"),
        include_str!("../../../../litmus/transmute/view-unaligned.reject.prvb"),
    ] {
        refused(source, "P0312", "prove");
    }
    for source in [
        include_str!("../../../../litmus/transmute/view-page.accept.prvb"),
        include_str!("../../../../litmus/transmute/view-mut-row.accept.prvb"),
        include_str!("../../../../litmus/transmute/view-mut-checked.accept.prvb"),
    ] {
        accepted(source);
    }
}

#[test]
fn nested_loans_write_the_original_word() {
    runs::runs(
        r#"
use foundation::mem::IntoBytes;

fn main() -> u32 {
    let mut word = 0u32;
    {
        let float = &mut word.view_mut<f32>();
        float.view_mut<u32>() = 42;
    }
    word
}
"#,
    );
}

#[test]
fn only_borrowed_slices_get_the_machine_size_bound() {
    runs::runs(
        r#"
use foundation::mem::IntoBytes;

fn flat(p: &[[u32; 2]]) -> (r: &[u32])
    gives(@(r.len() === p.len() * 2))
{
    p.view()
}

fn update(p: &mut [[u32; 2]]) {
    let r = &mut p.view_mut<[u32]>();
    if r.len() == 4 {
        r[2] = 42;
    }
}

fn main() -> u32 {
    let mut rows = [[1u32, 2], [3, 4]];
    update(&mut rows[0..2]);
    let ns = &flat(&rows[0..2]);
    if ns.len() != 4 || ns[1] != 2 || ns[3] != 4 {
        return 1;
    }
    ns[2]
}
"#,
    );
    refused(
        r#"
use foundation::mem::value_size;
use foundation::logical::Snap;

logic fn too_much(x: Snap<[[u32; 2]]>) -> @(value_size<[[u32; 2]]>(x) <= usize::MAX) {
    _
}

fn main() {}
"#,
        "P0312",
        "prove",
    );
}

#[test]
fn homogeneous_writers_account_for_the_whole_record() {
    accepted(include_str!(
        "../../../../litmus/bytes-class/generic-one-type.accept.prvb"
    ));
    accepted(include_str!(
        "../../../../litmus/layout-repr/c-one-type-generic.accept.prvb"
    ));
    runs::runs(
        "use foundation::mem::IntoBytes;
         #[repr(C)]
         #[derive(IntoBytes)]
         struct Quad<T: IntoBytes> { a: T, b: T, c: T, d: T }
         fn main() -> u32 {
            let q = Quad { a: 1u16, b: 2u16, c: 3u16, d: 42u16 };
            let a: [u16; 4] = q.transmute();
            if a[0] == 1 && a[1] == 2 && a[2] == 3 && a[3] == 42 { 42 } else { 1 }
         }",
    );
}

#[test]
fn checked_conversions_return_the_untouched_source_on_failure() {
    let source = include_str!("../../../../litmus/transmute/try-enum.accept.prvb");
    let read = source.split_once("fn main()").unwrap().0;
    runs::runs(&format!(
        "{read}
        fn main() -> u32 {{
            if read([0, 2]) == 0 && read([1, 1]) == 11 &&
               read([1, 2]) == 101 && read([7, 1]) == 102 {{ 42 }} else {{ 1 }}
        }}"
    ));
}

#[test]
fn checked_views_keep_the_lifetime_and_failure_proves_nothing_about_the_bytes() {
    for source in [
        include_str!("../../../../litmus/transmute/view-try.accept.prvb"),
        include_str!("../../../../litmus/transmute/view-try-returned.accept.prvb"),
        include_str!("../../../../litmus/transmute/view-try-slice.accept.prvb"),
    ] {
        accepted(source);
    }
    refused(
        include_str!("../../../../litmus/transmute/view-try-none.reject.prvb"),
        "P0312",
        "prove",
    );
    refused(
        include_str!("../../../../litmus/transmute/view-try-after-end.reject.prvb"),
        "P0224",
        "Alive",
    );
}

#[test]
fn checked_views_test_address_length_and_content() {
    runs::runs(
        r#"
use foundation::mem::IntoBytes;
use std::lifetime::{Alive, Lifetime, Ref};

fn table<k: Lifetime>(b: Ref<k, [u8]>) -> Option<Ref<k, [u32]>> needs(&Alive<k>) {
    b.try_view()
}

fn count(b: &[u8], n: usize, good: bool) -> bool {
    using b.lend() as r {
        match table(r) {
            Some(t) => {
                let a = &t.deref();
                good && a.len() == n
            },
            None => !good,
        }
    }
}

fn bit<k: Lifetime>(b: Ref<k, [u8]>) -> Option<Ref<k, bool>> needs(&Alive<k>) {
    b.try_view()
}

fn accepts(b: &[u8], v: u32) -> bool {
    using b.lend() as r {
        match bit(r) {
            Some(t) => if t.get() {
                v == 1
            } else {
                v == 0
            },
            None => v > 1,
        }
    }
}

fn main() -> u32 {
    let x = [0u32; 12];
    let b = &x.view<[u8]>();
    if b.len() != 48 {
        return 2;
    }
    let mut i = 0usize;
    while i < 16 {
        let mut n = 0usize;
        while n <= 33 {
            let good = i % 4 == 0 && n % 4 == 0;
            if !count(&b[i..i + n], n / 4, good) {
                return 3;
            }
            n = n + 1;
        }
        i = i + 1;
    }
    let input = [0u8, 1, 2, 255];
    if !accepts(&input[0..1], 0) || !accepts(&input[1..2], 1) {
        return 1;
    }
    if !accepts(&input[2..3], 2) || !accepts(&input[3..4], 255) {
        return 2;
    }
    if !accepts(&input[0..0], 2) || !accepts(&input[1..3], 2) {
        return 3;
    }
    let bytes = [0u8; 1];
    using bytes[0..0].lend() as r {
        match r.try_view<[()]>() {
            Some(_) => return 1,
            None => {},
        }
    }
    let units = [(); 5];
    using units[0..5].lend() as r {
        match r.try_view<[u8]>() {
            Some(_) => return 2,
            None => {},
        }
    }
    42
}
"#,
    );
}

#[test]
fn checked_views_return_the_exclusive_source_on_failure() {
    runs::runs(
        r#"
use foundation::mem::IntoBytes;

fn change(b: &mut [u8]) -> bool {
    using b.lend_mut() as r {
        match r.try_view<u32>() {
            Ok(mut word) => {
                word.deref_mut() = 42;
                true
            },
            Err(mut original) => {
                let a = &mut original.deref_mut();
                if a.len() == 1 {
                    a[0] = 7;
                }
                false
            },
        }
    }
}

fn main() -> u32 {
    let mut words = [0u32; 3];
    {
        let b = &mut words.view_mut<[u8]>();
        if b.len() != 12 {
            return 2;
        }
        if !change(&mut b[4..8]) {
            return 3;
        }
        if change(&mut b[1..5]) || change(&mut b[8..9]) {
            return 4;
        }
        if b[8] != 7 {
            return 5;
        }
    }
    words[1]
}
"#,
    );
}

#[test]
fn align_to_keeps_the_partition_and_needs_every_bit_pattern() {
    accepted(include_str!(
        "../../../../litmus/transmute/align-to.accept.prvb"
    ));
    refused(
        include_str!("../../../../litmus/transmute/align-to-bool.reject.prvb"),
        "P0225",
        "FromBytes",
    );
}

#[test]
fn align_to_at_every_offset_and_length() {
    runs::runs(
        r#"
use foundation::mem::IntoBytes;

fn cut(b: &[u8], start: usize, n: usize) -> bool {
    using b.lend() as r {
        let (x, y, z) = r.align_to<u32>();
        let left = &x.deref();
        let middle = &y.deref();
        let right = &z.deref();
        let gap = (4usize - start % 4) % 4;
        let p = if gap > n {
            n
        } else {
            gap
        };
        if p > n {
            return false;
        }
        left.len() == p && middle.len() == (n - p) / 4 && right.len() == (n - p) % 4
    }
}

fn main() -> u32 {
    let x = [0u32; 12];
    let b = &x.view<[u8]>();
    if b.len() != 48 {
        return 2;
    }
    let mut i = 0usize;
    while i < 16 {
        let mut n = 0usize;
        while n <= 33 {
            if !cut(&b[i..i + n], i, n) {
                return 3;
            }
            n = n + 1;
        }
        i = i + 1;
    }
    42
}
"#,
    );
}

#[test]
fn align_to_writes_three_disjoint_ranges() {
    runs::runs(
        r#"
use foundation::mem::IntoBytes;

fn set(s: &mut [u8]) -> bool {
    using s.lend_mut() as r {
        let (mut x, mut y, mut z) = r.align_to<u32>();
        let a = &mut x.deref_mut();
        let b = &mut y.deref_mut();
        let c = &mut z.deref_mut();
        if a.len() != 3 || b.len() != 1 || c.len() != 2 {
            return false;
        }
        a[2] = 3;
        b[0] = 42;
        c[0] = 9;
        true
    }
}

fn main() -> u32 {
    let mut words = [0u32; 3];
    {
        let bytes = &mut words.view_mut<[u8]>();
        if bytes.len() != 12 {
            return 1;
        }
        if !set(&mut bytes[1..10]) {
            return 2;
        }
        if bytes[3] != 3 || bytes[8] != 9 {
            return 3;
        }
    }
    words[1]
}
"#,
    );
}

#[test]
fn align_to_groups_whole_elements_and_preserves_empty_values() {
    runs::runs(
        r#"
fn main() -> u32 {
    let rows = [[7u8; 3]; 7];
    using rows[..].lend() as r {
        let (x, y, z) = r.align_to<u16>();
        let left = &x.deref();
        let middle = &y.deref();
        let right = &z.deref();
        if left.len() > 1 || right.len() != 1 - left.len() {
            return 1;
        }
        if middle.len() != 9 {
            return 2;
        }
        if middle[8] != 1799 {
            return 3;
        }
    }
    let units = [(); 5];
    using units[..].lend() as r {
        let (x, y, z) = r.align_to<u64>();
        let left = &x.deref();
        let middle = &y.deref();
        let right = &z.deref();
        if left.len() != 5 || middle.len() != 0 || right.len() != 0 {
            return 4;
        }
    }
    42
}
"#,
    );
}

#[test]
fn a_common_read_across_sparse_cells_stops_at_padding() {
    let src = r#"#[repr(C)]
#[derive(Copy)]
struct Slot { head: u8, body: u32 }

#[repr(C)]
union Frame { Raw([u8; 32776]), Cells([Slot; 4097]) }

fn read(frame: &Frame) -> [u8; 5] {
    frame.common(32764)
}

fn last(frame: &Frame) -> u32 {
    frame.common(32772)
}

fn main() {}"#;
    // The last four bytes of one slot and the first byte of the
    // next are adjacent. One byte further reaches the next gap.
    accepted(src);
    refused(&src.replace("32764", "32765"), "P0312", "prove");
    refused(&src.replace("32772", "32776"), "P0312", "prove");
}

#[test]
fn a_common_pointer_read_needs_an_entire_word_even_in_a_large_array() {
    let src = r#"use foundation::mem::size_of;

#[repr(C)]
union Words { Addresses([Ptr<u8>; 4097]), Integers([usize; 4097]) }

fn last(frame: &Words) -> usize {
    frame.common(4096 * size_of<usize>())
}

fn main() {}"#;
    accepted(src);
    refused(&src.replace("-> usize", "-> u8"), "P0312", "prove");
    refused(&src.replace("4096 *", "1 + 4095 *"), "P0312", "prove");
}

#[test]
fn a_read_proves_validity_even_for_an_unsized_type() {
    let program = r#"use foundation::logical::{List, Snap};
use foundation::mem::{TryFromBytes, FromBytes, IntoBytes, reads_valid, reads_bytes, layout_size};

logic fn valid<T: ?Discard + TryFromBytes>(
    b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x))
) -> @(T::valid(b)) {
    reads_valid<T>(b, x, r)
}

logic fn valid_slice<T: IntoBytes + FromBytes>(
    x: Snap<[T]>, _positive: @(0 < layout_size<T>()),
) -> @(<[T] as TryFromBytes>::valid(<[T] as IntoBytes>::bytes(x))) {
    reads_valid<[T]>(<[T] as IntoBytes>::bytes(x), x, reads_bytes<[T]>(x, _))
}

logic fn valid_text(x: Snap<str>) -> @(<str as TryFromBytes>::valid(<str as IntoBytes>::bytes(x))) {
    reads_valid<str>(<str as IntoBytes>::bytes(x), x, reads_bytes<str>(x, _))
}
fn main() {}"#;
    accepted(program);
    let missing = program
        .replace(", r: @(T::reads(b, x))", "")
        .replace("reads_valid<T>(b, x, r)", "reads_valid<T>(b, x, _)");
    refused(&missing, "P0312", "proves");
}

#[test]
fn opening_a_common_read_selects_the_active_bytes() {
    // The law covers any offset and length inside both variants.
    // Its proof removes the totalizing suffix using the field widths.
    let program = r#"use foundation::mem::{IntoBytes, common_bytes, part, first_part, bytes_len, part_size};
use foundation::logical::{Snap, repeat, len};

#[repr(C)]
union Choice { A(u32), B([u8; 4]) }

logic fn active(u: Snap<Choice>, o: Nat, n: Nat, _range: @(o + n <= 4)) -> @(
    common_bytes<Choice>(u, o, n) === match u {
        Choice::A(x) => part(<u32 as IntoBytes>::bytes(x), o, n),
        Choice::B(b) => part(<[u8; 4] as IntoBytes>::bytes(b), o, n),
    }
) {
    let _opened = prove!(common_bytes<Choice>(u, o, n) === unfold!(common_bytes<Choice>(u, o, n)));
    let _len: @(len(match u {
        Choice::A(x) => part(<u32 as IntoBytes>::bytes(x), o, n),
        Choice::B(b) => part(<[u8; 4] as IntoBytes>::bytes(b), o, n),
    }) === n) = match u {
        Choice::A(x) => {
            let _s = bytes_len<u32>(x);
            let _p = part_size(<u32 as IntoBytes>::bytes(x), o, n, _);
            _
        },
        Choice::B(b) => {
            let _s = bytes_len<[u8; 4]>(b);
            let _p = part_size(<[u8; 4] as IntoBytes>::bytes(b), o, n, _);
            _
        },
    };
    let _trim = first_part(match u {
        Choice::A(x) => part(<u32 as IntoBytes>::bytes(x), o, n),
        Choice::B(b) => part(<[u8; 4] as IntoBytes>::bytes(b), o, n),
    }, repeat(n, snap!(0u8)), n, _len);
    _
}
fn main() {}"#;
    accepted(program);
    let shifted = program.replacen("::bytes(x), o, n", "::bytes(x), o + 1, n", 1);
    refused(&shifted, "P0312", "proves");
}

#[test]
fn opening_a_common_read_uses_the_payloads_writer() {
    accepted(
        r#"use foundation::mem::{IntoBytes, common_bytes, part};
use foundation::logical::{Snap, append, repeat};

#[repr(C)]
union Choice<T: Copy + IntoBytes> { A(T), B([u8; 4]) }

logic fn active<T: Copy + IntoBytes>(u: Snap<Choice<T>>, o: Nat, n: Nat) -> @(
    common_bytes<Choice<T>>(u, o, n) === part(append(match u {
        Choice::A(x) => part(<T as IntoBytes>::bytes(x), o, n),
        Choice::B(b) => part(<[u8; 4] as IntoBytes>::bytes(b), o, n),
    }, repeat(n, snap!(0u8))), 0, n)
) {
    let _opened = prove!(common_bytes<Choice<T>>(u, o, n) === unfold!(common_bytes<Choice<T>>(u, o, n)));
    _
}
fn main() {}"#,
    );
}

#[test]
fn a_missing_union_equation_never_means_all_zeros() {
    // Two distinct A variants can have different first bytes, even
    // though the payload has neither a fixed layout nor a writer.
    refused(
        r#"use foundation::mem::common_bytes;
use foundation::logical::Snap;
#[derive(Copy)]
struct Opaque { a: u8, b: u32 }
#[repr(C)]
union Choice { A(Opaque), B(u8) }
logic fn forget(a: Snap<Choice>, b: Snap<Choice>) -> @(
    common_bytes<Choice>(a, 0, 1) === common_bytes<Choice>(b, 0, 1)
) {
    let _left = prove!(common_bytes<Choice>(a, 0, 1) === unfold!(common_bytes<Choice>(a, 0, 1)));
    let _right = prove!(common_bytes<Choice>(b, 0, 1) === unfold!(common_bytes<Choice>(b, 0, 1)));
    _
}
fn main() {}"#,
        "P0312",
        "proves",
    );
}

#[test]
fn a_union_observes_the_address_of_its_own_pointer() {
    let program = r#"use foundation::mem::{layout_size, common_bytes, digits, part};
use foundation::logical::{append, repeat};

#[repr(C)]
union Choice {
    A(usize),
    B(Ptr<u32>),
    C(Option<Ptr<u8>>),
}

fn read(p: Ptr<u32>, q: Option<Ptr<u8>>) {
    let b = Choice::B(p);
    let c = Choice::C(q);
    let _x = prove!(
        common_bytes<Choice>(snap!(b), 0, layout_size<usize>())
            === unfold!(common_bytes<Choice>(snap!(b), 0, layout_size<usize>()))
    );
    prove!(
        common_bytes<Choice>(snap!(b), 0, layout_size<usize>())
            === part(
                append(
                    part(digits(p.addr(), layout_size<usize>()), 0, layout_size<usize>()),
                    repeat(layout_size<usize>(), snap!(0u8)),
                ),
                0,
                layout_size<usize>(),
            )
    );
    let _y = prove!(
        common_bytes<Choice>(snap!(c), 0, layout_size<usize>())
            === unfold!(common_bytes<Choice>(snap!(c), 0, layout_size<usize>()))
    );
    prove!(
        common_bytes<Choice>(snap!(c), 0, layout_size<usize>())
            === part(
                append(
                    part(digits(q.addr(), layout_size<usize>()), 0, layout_size<usize>()),
                    repeat(layout_size<usize>(), snap!(0u8)),
                ),
                0,
                layout_size<usize>(),
            )
    );
}

fn main() {}"#;
    accepted(program);
    let wrong = program.replacen("digits(p.addr()", "digits(q.addr()", 1);
    refused(&wrong, "P0312", "cannot prove");
}

#[test]
fn common_bytes_place_padded_fields_at_their_declared_offsets() {
    let program = r#"use foundation::mem::{IntoBytes, common_bytes, common_place, part, layout_size};
use foundation::logical::{Snap, List, append, repeat};

#[repr(C)]
#[derive(Copy)]
struct Padded { a: u8, b: u32 }
#[repr(C)]
union Choice { A(Padded), B([u8; 8]) }

logic fn active(u: Snap<Choice>, o: Nat, n: Nat) -> @(
    common_bytes<Choice>(u, o, n) === part(append(match u {
        Choice::A(x) => part(common_place(common_place(
            common_place(List::Nil, 0, <u8 as IntoBytes>::bytes(x.a)),
            4, <u32 as IntoBytes>::bytes(x.b)),
            layout_size<Padded>(), List::Nil), o, n),
        Choice::B(b) => part(<[u8; 8] as IntoBytes>::bytes(b), o, n),
    }, repeat(n, snap!(0u8))), 0, n)
) {
    let _opened = prove!(common_bytes<Choice>(u, o, n) === unfold!(common_bytes<Choice>(u, o, n)));
    _
}
fn main() {}"#;
    accepted(program);
    let wrong = program.replace("4, <u32", "3, <u32");
    refused(&wrong, "P0312", "proves");

    let cell = r#"use foundation::mem::{IntoBytes, common_bytes, common_place, part, layout_size};
use foundation::logical::{List, append, repeat};
#[repr(C)]
#[derive(Copy)]
struct Padded { a: u8, b: u32 }
#[repr(C)]
union U { A([Padded; 1]), Other(u8) }
fn inspect(a: u8, b: u32) {
    let u = U::A([Padded { a: a, b: b }]);
    let _see = prove!(common_bytes<U>(snap!(u), 0, 1) === unfold!(common_bytes<U>(snap!(u), 0, 1)));
    prove!(common_bytes<U>(snap!(u), 0, 1) === part(append(
        part(append(common_place(common_place(
            common_place(List::Nil, 0, <u8 as IntoBytes>::bytes(snap!(a))),
            4, <u32 as IntoBytes>::bytes(snap!(b))),
            layout_size<Padded>(), List::Nil), List::Nil), 0, 1),
        repeat(1, snap!(0u8))), 0, 1));
}
fn main() {}"#;
    accepted(cell);
    let wrong = cell.replace("4, <u32", "3, <u32");
    refused(&wrong, "P0312", "cannot prove");

    // Even for a large array, there is a single equation for a cell.
    accepted(
        r#"use foundation::mem::common_bytes;
use foundation::logical::Snap;
#[repr(C)]
#[derive(Copy)]
struct Padded { a: u8, b: u32 }
#[repr(C)]
union Frame { A([Padded; 4097]), B([u8; 32776]) }
logic fn opened(u: Snap<Frame>, o: Nat, n: Nat) -> @(
    common_bytes<Frame>(u, o, n) === unfold!(common_bytes<Frame>(u, o, n))
) {
    _
}
fn main() {}"#,
    );
}

#[test]
fn a_common_byte_uses_the_stored_tag_or_the_inner_unions_active_member() {
    let tag = r#"use foundation::mem::{common_bytes, common_place, part, digits, layout_size};
use foundation::logical::{List, append, repeat};
#[repr(C, u8)]
#[derive(Copy)]
enum E { A = 17, B(u32) = 91 }
#[repr(C)]
union U { Tag(E), Other(u8) }
fn inspect(x: u32) {
    let u = U::Tag(E::B(x));
    let _see = prove!(common_bytes<U>(snap!(u),0,1) === unfold!(common_bytes<U>(snap!(u),0,1)));
    prove!(common_bytes<U>(snap!(u),0,1) === part(append(
        part(common_place(digits(91,1),layout_size<E>(),List::Nil),0,1),
        repeat(1,snap!(0u8))),0,1));
}
fn main() {}"#;
    accepted(tag);
    let ordinal = tag.replace("digits(91,", "digits(1,");
    refused(&ordinal, "P0312", "cannot prove");

    let inner = r#"use foundation::mem::{IntoBytes, common_bytes, common_place, part, layout_size};
use foundation::logical::{List, append, repeat};
#[repr(C)]
#[derive(Copy)]
union Inner { X(u8), Y(u32) }
#[repr(C)]
union U { Word(Inner), Other(u8) }
fn inspect(x: u32) {
    let u = U::Word(Inner::Y(x));
    let _see = prove!(common_bytes<U>(snap!(u),0,1) === unfold!(common_bytes<U>(snap!(u),0,1)));
    prove!(common_bytes<U>(snap!(u),0,1) === part(append(
        part(common_place(<u32 as IntoBytes>::bytes(snap!(x)),layout_size<Inner>(),List::Nil),0,1),
        repeat(1,snap!(0u8))),0,1));
}
fn main() {}"#;
    accepted(inner);
    let wrong = inner.replace("bytes(snap!(x))", "bytes(snap!(0u32))");
    refused(&wrong, "P0312", "cannot prove");
}

#[test]
fn a_field_of_unknown_layout_does_not_hide_its_neighbor() {
    let program = r#"use foundation::mem::{IntoBytes, common_bytes, common_place, part, layout_size};
use foundation::logical::{Snap, List, append, repeat};

#[derive(Copy)]
struct Opaque { x: u8 }
#[repr(C)]
#[derive(Copy)]
struct Pair { a: u8, b: Opaque }
#[repr(C)]
union Choice { A(Pair), B(u8) }

logic fn active(u: Snap<Choice>, o: Nat, n: Nat) -> @(
    common_bytes<Choice>(u, o, n) === part(append(match u {
        Choice::A(x) => part(common_place(common_place(
            common_place(List::Nil, 0, <u8 as IntoBytes>::bytes(x.a)),
            1, common_bytes<Opaque>(x.b, 0, layout_size<Opaque>())),
            layout_size<Pair>(), List::Nil), o, n),
        Choice::B(b) => part(<u8 as IntoBytes>::bytes(b), o, n),
    }, repeat(n, snap!(0u8))), 0, n)
) {
    let _opened = prove!(common_bytes<Choice>(u, o, n) === unfold!(common_bytes<Choice>(u, o, n)));
    _
}
fn main() {}"#;
    accepted(program);
    // Retain an observation for the unknown field too. Replacing it
    // by a string of zeros would make the following equation false.
    let wrong = program.replace(
        "common_bytes<Opaque>(x.b, 0, layout_size<Opaque>())",
        "repeat(layout_size<Opaque>(), snap!(0u8))",
    );
    refused(&wrong, "P0312", "proves");
}

#[test]
fn validity_yields_a_readable_snapshot_only_with_the_element_law_and_count_bound() {
    let program = r#"use foundation::logical::{List, Snap, len};
use foundation::mem::{
    TryFromBytes, layout_size, USIZE_MAX, valid_bool_reads, valid_u8_reads, valid_slice_reads,
};

logic fn flags(
    b: List<Snap<u8>>,
    valid: @(<[bool] as TryFromBytes>::valid(b)),
    bound: @(len(b) / layout_size<bool>() <= USIZE_MAX),
) -> @(exists |s: Snap<[bool]>| <[bool] as TryFromBytes>::reads(b, s)) {
    valid_slice_reads<bool>(b, valid, bound, |bs: List<Snap<u8>>| |h| valid_bool_reads(bs, h))
}

logic fn octets(
    b: List<Snap<u8>>,
    valid: @(<[u8] as TryFromBytes>::valid(b)),
    bound: @(len(b) / layout_size<u8>() <= USIZE_MAX),
) -> @(exists |s: Snap<[u8]>| <[u8] as TryFromBytes>::reads(b, s)) {
    valid_slice_reads<u8>(b, valid, bound, |bs: List<Snap<u8>>| |h| valid_u8_reads(bs, h))
}
fn main() {}"#;
    accepted(program);
    let missing_bound = program
        .replace(
            "    bound: @(len(b) / layout_size<bool>() <= USIZE_MAX),",
            "",
        )
        .replace(
            "valid_slice_reads<bool>(b, valid, bound,",
            "valid_slice_reads<bool>(b, valid, _,",
        );
    refused(&missing_bound, "P0312", "proves");
    let missing_law = program.replace("valid_bool_reads(bs, h)", "_");
    refused(&missing_law, "P0312", "proves");
}

#[test]
fn fixed_array_readers_keep_the_count_independently_of_byte_size() {
    let program = r#"use foundation::logical::List;
use foundation::mem::{valid_array_reads, valid_unit_reads, valid_bool_reads, layout_fits, TryFromBytes};

logic fn fixed<const N: usize>(
    b: List<Snap<u8>>,
    v: @(<[bool; N] as TryFromBytes>::valid(b)),
    ready: @(layout_fits<[bool; N]>()),
) -> @(exists |s: Snap<[bool; N]>| <[bool; N] as TryFromBytes>::reads(b, s)) {
    valid_array_reads<bool, N>(b, v, ready, |xs: List<Snap<u8>>| |h| valid_bool_reads(xs, h))
}

logic fn empty(b: List<Snap<u8>>, v: @(<[(); 17] as TryFromBytes>::valid(b))) -> @(
    exists |s: Snap<[(); 17]>| <[(); 17] as TryFromBytes>::reads(b, s)
) {
    valid_array_reads<(), 17>(b, v, _, |xs: List<Snap<u8>>| |h| valid_unit_reads(xs, h))
}
fn main() {}"#;
    accepted(program);
    let missing_layout = program
        .replace("    ready: @(layout_fits<[bool; N]>()),\n", "")
        .replace("b, v, ready,", "b, v, _,");
    refused(&missing_layout, "P0312", "proves");
    let wrong_count = program.replace("valid_array_reads<(), 17>", "valid_array_reads<(), 0>");
    refused(&wrong_count, "P0312", "does not prove the proposition");
}

#[test]
fn scalar_and_text_readers_supply_the_missing_direction_of_validity() {
    let mut source =
        String::from("use foundation::logical::List;\nuse foundation::mem::TryFromBytes;\n");
    for ty in [
        "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
        "f64", "char", "str",
    ] {
        source.push_str(&format!(
            r#"
logic fn read_{ty}(b: List<Snap<u8>>, h: @(<{ty} as TryFromBytes>::valid(b))) -> @(
    exists |x: Snap<{ty}>| <{ty} as TryFromBytes>::reads(b, x)
) {{
    foundation::mem::valid_{ty}_reads(b, h)
}}
"#,
        ));
    }
    source.push_str("fn main() {}");
    accepted(&source);
    let misapplied = source.replace("valid_u16_reads(b, h)", "valid_u16_reads(b, _)");
    let missing = misapplied.replace(", h: @(<u16 as TryFromBytes>::valid(b))", "");
    refused(&missing, "P0312", "proves");
}

#[test]
fn every_validator_supplies_a_reading_at_an_admitted_layout() {
    let program = r#"
use foundation::logical::List;
use foundation::mem::{TryFromBytes, layout_fits};

#[repr(C)]
#[derive(TryFromBytes)]
struct Limit {
    n: u8,
    #[check(n <= 100)] small: @(n <= 100),
}
#[repr(C, u8)]
#[derive(TryFromBytes)]
enum Message { Empty, Data(Limit, bool) }

logic fn decode<T: ?Discard + TryFromBytes>(
    b: List<Snap<u8>>,
    h: @(T::valid(b)),
    f: @(layout_fits<T>()),
) -> @(exists |x: Snap<T>| T::reads(b, x)) {
    T::complete(b, h, f)
}

logic fn messages(
    b: List<Snap<u8>>,
    h: @(<[Message] as TryFromBytes>::valid(b)),
    f: @(layout_fits<[Message]>()),
) -> @(exists |x: Snap<[Message]>| <[Message] as TryFromBytes>::reads(b, x)) {
    <[Message] as TryFromBytes>::complete(b, h, f)
}

// A read-only signed tag has no writer from which to recover the
// snapshot. The validity proof must select the right constructor.
#[repr(isize)]
#[derive(TryFromBytes)]
enum Code { Cold = -2, Warm, Hot = 31 }

logic fn code(
    b: List<Snap<u8>>,
    h: @(<Code as TryFromBytes>::valid(b)),
) -> @(exists |x: Snap<Code>| <Code as TryFromBytes>::reads(b, x)) {
    decode<Code>(b, h, _)
}

fn main() {}
"#;
    accepted(program);
    let generic = format!(
        "{}fn main() {{}}",
        program.split_once("logic fn messages").unwrap().0
    );
    let unchecked = generic
        .replace("h: @(T::valid(b)),", "")
        .replace("T::complete(b, h, f)", "T::complete(b, _, f)");
    refused(&unchecked, "P0312", "proves");
    let unbounded = generic
        .replace("f: @(layout_fits<T>()),", "")
        .replace("T::complete(b, h, f)", "T::complete(b, h, _)");
    refused(&unbounded, "P0312", "proves");
}
