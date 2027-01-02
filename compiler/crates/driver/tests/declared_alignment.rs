//! `#[repr(align(..))]` in proofs and on every backend (`layout.repr.align`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const TYPES: &str = "
use foundation::mem::{align_of, is_pow2, layout_align, layout_size, size_of};
use std::mem::Ptr;

#[repr(align(A))]
struct At<T, const A: usize> { v: T }
#[repr(align(A))]
struct Held<const A: usize> { p: Ptr<u32> }
#[repr(align(A))]
struct Empty<const A: usize> { bytes: [u8; 0] }
";

/// The bodies of `shared` and `optional` are compiled for alignments they
/// do not know.
#[test]
fn each_instance_has_its_own_alignment() {
    let main = r#"
logic fn none() -> @(layout_size<Empty<16>>() === 0 && layout_align<Empty<16>>() === 1) { _ }
logic fn null_is_none() -> @(layout_size<Option<Held<8>>>() === 8) { _ }
logic fn null_is_none_beside_padding() -> @(layout_size<Option<Held<16>>>() === 16) { _ }
logic fn no_power() -> @(layout_align<At<u8, 100>>() === 1) { _ }

fn shared<T, const A: usize>() -> (usize, usize, usize, usize) {
    let one = size_of<At<T, A>>();
    let row = size_of<[At<T, A>; 3]>();
    let beside = size_of<(u8, At<T, A>)>();
    let align = align_of<(u8, At<T, A>)>();
    (one, row, beside, align)
}

fn optional<const A: usize>() -> usize { size_of<Option<Held<A>>>() }

fn main() -> u32 {
    if size_of<Empty<16>>() != 0 || align_of<Empty<16>>() != 1 { return 1; }
    if optional<8>() != 8 || optional<16>() != 16 { return 2; }
    let (one, row, beside, align) = shared<u8, 32>();
    if one != 32 || row != 96 || beside != 64 || align != 32 { return 3; }
    let (one, row, beside, align) = shared<u8, 1>();
    if one != 1 || row != 3 || beside != 2 || align != 1 { return 4; }
    let (one, row, beside, align) = shared<u64, 2>();
    if one != 8 || row != 24 || beside != 16 || align != 8 { return 5; }
    42
}
"#;
    runs(&format!("{TYPES}{main}"));
}

/// No program is built with a type that is aligned to a number which is no
/// alignment, be it that of a value, or one that is only pointed to.
#[test]
fn a_number_that_is_no_alignment_is_not_built() {
    let program = |items: &str, main: &str| {
        format!("{TYPES}{items}\nfn main() -> u32 {{\n    {main}\n    42\n}}")
    };
    // no value has the types that `behind` and `both` ask for
    let items = "
struct Behind<T, const A: usize> { p: Option<Ptr<At<T, A>>> }
fn behind<T, const A: usize>() -> usize { size_of<Behind<T, A>>() }
fn both<T>(_x: T) -> usize { size_of<Ptr<At<T, 48>>>() }
fn borrowed<const A: usize>(at: &At<u8, A>) -> u8 { at.v }";
    for (main, name, number) in [
        ("let _a: At<u8, 100> = At { v: 1 };", "At<u8, 100>", "100"),
        ("let _n = align_of<At<u8, 0>>();", "At<u8, 0>", "0"),
        (
            "let _n = size_of<Held<{1 << 29}>>();",
            "Held<536870912>",
            "536870912",
        ),
        ("let _n = behind<u32, 24>();", "At<u32, 24>", "24"),
        ("let _n = both<u16>(7);", "At<u16, 48>", "48"),
        (
            "let a: At<u8, 6> = At { v: 1 }; let _b = borrowed<6>(&a);",
            "At<u8, 6>",
            "6",
        ),
    ] {
        let message = format!("{name}` cannot be built: its alignment {number} is not a power");
        refused(&program(items, main), "P0901", &message);
    }
    runs(&program(items, "if behind<u32, 32>() != 8 { return 1; }"));
}

/// A proof about a type whose alignment is a parameter knows neither the
/// alignment, nor whether a null pointer is left for `None`.
#[test]
fn an_unknown_alignment_is_not_computed() {
    for claim in [
        "<const A: usize>() -> @(layout_align<Held<A>>() === A)",
        "<const A: usize>() -> @(layout_align<At<u8, A>>() === layout_align<u8>())",
        "<const A: usize>() -> @(layout_size<Option<Held<A>>>() === 8)",
        "<const A: usize>() -> @(layout_size<Option<Held<A>>>() === layout_size<Held<A>>())",
        // a type without bytes is not aligned, and 100 is no alignment
        "<const A: usize>(power: @(is_pow2(A))) -> @(layout_align<Empty<A>>() === A)",
        "() -> @(layout_align<Empty<16>>() === 16)",
        "() -> @(layout_align<At<u8, 100>>() === 100)",
    ] {
        let program = format!("{TYPES}logic fn claim{claim} {{ _ }}\nfn main() {{}}");
        refused(&program, "P0312", "");
    }
}

/// A struct's `repr` is written in its module's spec, in the spec's names
/// (`mod.spec.fields`).
#[test]
fn a_struct_of_a_spec_is_aligned_as_the_spec_says() {
    let module = |attribute: &str, own: &str, align: &str| {
        format!(
            "use foundation::mem::layout_align;\n\
             spec mod cells {{\n    {attribute}\n    pub struct Cell<const A: usize> {{ .., }}\n}}\n\
             impl mod cells {{\n    {own}\n    struct Cell<const B: usize> {{ x: u8 }}\n}}\n\
             fn same() -> @(layout_align<cells::Cell<64>>() === {align}) {{ _ }}\n\
             fn main() -> u32 {{ 42 }}"
        )
    };
    let aligned = "#[repr(align(A))]";
    runs(&module(aligned, "", "64"));
    runs(&module("", "", "1"));
    refused(&module(aligned, "", "1"), "P0312", "");
    refused(&module("#[repr(align(24))]", "", "24"), "P0296", "24");
    refused(
        &module("", "#[repr(align(B))]", "64"),
        "P0252",
        "in the spec",
    );
}

#[test]
fn fixed_layouts_reduce_in_proofs_and_in_shared_code() {
    runs(
        r#"
use foundation::mem::{align_of, layout_align, layout_size, size_of};
#[repr(transparent)]
struct Wrapper<T> { inner: T }
#[repr(C)]
struct Rgb<T> { r: T, g: T, b: T }
#[repr(C, align(16))]
struct Packet { values: Rgb<u8> }
#[repr(C)]
union Word { Number(u32), Bytes([u8; 6]) }

logic fn same<T>() -> @(layout_size<Wrapper<T>>() === layout_size<T>()
    && layout_align<Wrapper<T>>() === layout_align<T>()) { _ }
logic fn triple<T>() -> @(layout_size<Rgb<T>>() === layout_size<[T; 3]>()) { _ }
logic fn word() -> @(layout_size<Word>() === 8 && layout_align<Word>() === 4) { _ }
fn width<T>() -> usize { size_of<Wrapper<Rgb<T>>>() }
fn main() -> u32 {
    if width<u8>() != 3 || width<u64>() != 24 { return 1; }
    if size_of<Packet>() != 16 || align_of<Packet>() != 16 { return 2; }
    if size_of<Word>() != 8 { return 3; }
    42
}
"#,
    );
}

#[test]
fn two_fields_that_may_have_bytes_cannot_be_transparent() {
    refused(
        "#[repr(transparent)] struct Pair<T, U> { x: T, y: U } fn main() {}",
        "P0296",
        "may both have bytes",
    );
}

#[test]
fn sparse_tags_round_trip_in_shared_and_concrete_code() {
    runs(
        r#"
use foundation::mem::{align_of, layout_size, size_of};
#[repr(i8)]
enum Code { Bad = -1, Ok, Last = 127 }
#[repr(C, u16)]
enum Message<T> { Empty = 4, Data(T) = 550, Done }
#[repr(C, u8)]
enum Slot { Empty, Full(Ptr<u32>) }

logic fn stored() -> @(layout_size<Slot>() === 2 * layout_size<usize>()) { _ }
logic fn small() -> @(layout_size<Code>() === 1 && layout_size<Message<u32>>() === 8) { _ }
fn code(c: Code) -> u32 {
    match c { Code::Bad => 1, Code::Ok => 2, Code::Last => 3 }
}
fn read<T>(x: Message<T>) -> u32 {
    match x { Message::Empty => 1, Message::Data(_) => 2, Message::Done => 3 }
}
fn width<T>() -> usize { size_of<Message<T>>() }
fn main() -> u32 {
    if width<u32>() != 8 || width<u8>() != 4 || align_of<Code>() != 1 { return 1; }
    if code(Code::Bad) != 1 || code(Code::Ok) != 2 || code(Code::Last) != 3 { return 2; }
    if read(Message::Data(9u32)) != 2 || read<u8>(Message::Done) != 3 { return 3; }
    42
}
"#,
    );
}

#[test]
fn offsets_include_padding_and_require_a_visible_stored_field() {
    runs(
        r#"
#[repr(C)]
struct Row { flag: u8, count: u32, last: u8 }
#[repr(transparent)]
struct Key<T> { data: T }
logic fn start<T>() -> @(offset_of!(Key<T>, data) === 0) { _ }
fn first<T>() -> usize { offset_of!(Key<T>, data) }
logic fn offsets() -> @(offset_of!(Row, count) === 4 && offset_of!(Row, last) === 8) { _ }
fn main() -> u32 {
    if offset_of!(Row, count) != 4 || offset_of!(Row, last) != 8 { return 1; }
    if offset_of!(Key<u64>, data) != 0 || first<u32>() != 0 { return 2; }
    42
}
"#,
    );
    refused(
        include_str!("../../../../litmus/layout-repr/c-offset-is-padded.reject.prvb"),
        "P0312",
        "cannot prove",
    );
    for source in [
        include_str!("../../../../litmus/layout-repr/offset-of-a-proof.reject.prvb"),
        include_str!("../../../../litmus/layout-repr/offset-without-repr.reject.prvb"),
        "#[repr(align(8))] struct Row { x: u32 } fn f() -> usize { offset_of!(Row, x) }",
    ] {
        refused(source, "P0329", "no known offset");
    }
}

#[test]
fn oversized_offsets_are_zero_in_proofs_but_cannot_be_built() {
    let big = "
#[repr(C)]
struct Big { a: [u8; 9223372036854775807], b: u32 }
logic fn proof() -> @(offset_of!(Big, b) === 0) { _ }
";
    let w = workspace::Workspace::new();
    w.write("main.prvb", format!("{big}fn main() {{}}"));
    let out = w.run(&["build", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // Even the first field has to check the rest of the record. A part
    // exceeding the limit can itself have size zero in the proof layout.
    for (record, field) in [("Big", "b"), ("Big", "a"), ("Nested", "last")] {
        w.write(
            "main.prvb",
            format!(
                "{big}
#[repr(C)]
struct Nested {{ first: u8, middle: Big, last: u8 }}
fn main() -> u32 {{ if offset_of!({record}, {field}) == 0 {{ 1 }} else {{ 2 }} }}"
            ),
        );
        let out = w.run(&["build", "main.prvb"]);
        let shown = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{record}.{field}");
        assert!(
            shown.contains("P0901") && shown.contains("size limit"),
            "{record}.{field}: {shown}"
        );
    }
}

#[test]
fn unsupported_alignment_identifies_the_expression() {
    refused(
        "fn four() -> usize { 4 }
         #[repr(align(four()))] struct S { n: u8 }
         fn main() {}",
        "P0300",
        "this alignment expression",
    );
}

#[test]
fn an_alignment_may_be_the_size_of_another_type() {
    runs(
        "use std::mem::{align_of, size_of};
struct B { x: u32, y: u32 }
#[repr(align(size_of<B>()))] struct S { n: u8 }
fn main() -> u32 { if align_of<S>() == 8 && size_of<S>() == 8 { 42 } else { 1 } }",
    );
}

#[test]
fn field_offsets_use_the_instantiated_layout() {
    runs(
        r#"
#[repr(C)]
struct P<T> { a: u8, h: @(a === a), b: T, c: u16 }
#[repr(C)]
struct Q<T> { a: u64, b: u8, c: T }
#[repr(C)]
struct A<const N: usize> { a: [u8; N], b: u32 }
fn second<T>() -> (n: usize) gives(@(n === offset_of!(P<T>, b))) { offset_of!(P<T>, b) }
fn third<T>() -> usize { offset_of!(P<T>, c) }
fn unpadded<T>() -> usize { offset_of!(Q<T>, c) }
fn after<const N: usize>() -> usize { offset_of!(A<N>, b) }
fn word() -> (n: usize) gives(@(n === 4)) { second<u32>() }
fn main() -> u32 {
    if word() != 4 || second<u8>() != 1 || second<u64>() != 8 { return 1; }
    if third<u8>() != 2 || third<u64>() != 16 { return 2; }
    if second<()>() != 1 || third<()>() != 2 { return 3; }
    if unpadded<u16>() != 10 || unpadded<u8>() != 9 { return 4; }
    if after<3>() != 4 || after<5>() != 8 { return 5; }
    42
}
"#,
    );
}

#[test]
fn a_generic_offset_is_neither_constant_nor_exempt_from_the_size_limit() {
    refused(
        "#[repr(C)] struct P<T> { a: u8, b: T }
         fn offset<T>() -> (n: usize) gives(@(n === offset_of!(P<T>, b))) { offset_of!(P<T>, b) }
         fn wrong() -> (n: usize) gives(@(n === 1)) { offset<u32>() }
         fn main() {}",
        "P0312",
        "cannot prove",
    );

    let w = workspace::Workspace::new();
    for field in ["first", "last"] {
        w.write(
            "main.prvb",
            format!(
                "#[repr(C)] struct Big<T> {{ first: [u8; 9223372036854775807], last: T }}
                 fn offset<T>() -> usize {{ offset_of!(Big<T>, {field}) }}
                 fn main() -> u32 {{ if offset<u32>() == 0 {{ 1 }} else {{ 2 }} }}"
            ),
        );
        let out = w.run(&["build", "main.prvb"]);
        let shown = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && shown.contains("P0901"),
            "{field}: {shown}"
        );
    }
}

#[test]
fn transparent_text_and_slice_tails_can_be_borrowed() {
    runs(
        "#[repr(transparent)] struct Path { text: str }
         #[repr(transparent)] struct Data<T> { items: [T] }
         fn text(p: &Path) -> &str { &p.text }
         fn bytes(data: &mut Data<u8>) -> &mut [u8] { &mut data.items }
         fn main() -> u32 { 42 }",
    );
    refused(
        include_str!("../../../../litmus/coerce/text-by-value.reject.prvb"),
        "P0263",
        "`Path` is unsized",
    );
}

#[test]
fn layout_fits_distinguishes_overflow_from_an_empty_value() {
    let prelude = "
use foundation::mem::{layout_align, layout_fits, layout_size};
#[repr(C)]
struct Big { a: [u8; 9223372036854775807], b: u32 }
#[repr(C)]
struct Small { a: u8, b: Big }
#[repr(C, u8)]
enum Tagged { A, B(Big) }
#[repr(transparent)]
struct Words { data: [u32] }
#[repr(transparent)]
struct WithEmpty { empty: [Big; 0], data: [u8] }
fn main() {}
";
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        format!(
            "{prelude}
             logic fn empty() -> @(layout_fits<()>() && layout_fits<[u16; 0]>()) {{ _ }}
             logic fn sizes() -> @(layout_size<Big>() === 0 && layout_size<Small>() === 1) {{ _ }}
             logic fn over() -> @(!layout_fits<Big>() && !layout_fits<Small>()) {{ _ }}
             logic fn text() -> @(layout_align<str>() === 1 && layout_fits<str>()) {{ _ }}
             logic fn words() -> @(layout_align<Words>() === 4 && layout_fits<[u32]>()) {{ _ }}"
        ),
    );
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for name in [
        "Big",
        "Small",
        "[Big; 0]",
        "[Big]",
        "WithEmpty",
        "Tagged",
        "T",
    ] {
        refused(
            &format!("{prelude}logic fn bad<T>() -> @(layout_fits<{name}>()) {{ _ }}"),
            "P0312",
            "",
        );
    }
    refused(
        &format!("{prelude}logic fn bad() -> @(layout_size<Words>() === 4) {{ _ }}"),
        "P0263",
        "",
    );
}

#[test]
fn repeating_a_value_zero_times_still_evaluates_it_once() {
    runs::runs(
        "fn bump(n: &mut u32) -> u8 {
             if *n == 0 { *n = 1; } else { *n = 2; }
             7
         }
         fn repeat<const N: usize>(x: u8) -> [u8; N] { [x; N] }
         fn main() -> u32 {
             let mut n = 0u32;
             let empty = [bump(&mut n); 0];
             if n != 1 || empty.len() != 0 { return 1; }
             let a = repeat<0>(3);
             let b = repeat<2>(4);
             if a.len() != 0 || b[1] != 4 { return 2; }
             42
         }",
    );
}
