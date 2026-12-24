//! Bytes that lie in the value itself (`mem.inline-block`), on every backend.

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::runs;
use workspace::Workspace;

const WORD: &str = r#"
use foundation::corp::{AllocId, Fresh};
use foundation::logical::{trans, Nat};
use foundation::mem::{is_pow2, layout_align, Loc};
use std::boxed::Box;
use std::heap::{init, take, Bytes};
use std::mem::{InlineBlock, Ptr, INLINE};
use std::perm::{Abort, Heap};

// Writes `x` in a block of one word and reads it back.
fn through<a: Loc, al: Nat, from: AllocId>(p: Ptr<u8>, x: u32) -> (r: u32)
    needs(&Heap, block: Fresh<a, 4, al, from>, at: @(p.loc() === a), @(is_pow2(al)), @(layout_align<u32>() <= al))
    gives(Fresh<a, 4, al, from>)
{
    let (bytes, ticket) = Heap::adopt(p, block);
    let (cell, spent) = bytes.into_grant<u32>();
    let q: Ptr<u32> = p.cast();
    let there: @(q.loc() === a) = trans(_, at);
    let (r, empty) = take(q, init(q, cell, x));
    let back = Heap::release<{a}, 4, {al}, {from}>(Bytes::from_grant(empty, spent), ticket);
    r # (back)
}
"#;

/// The Heap takes a block as it takes any allocator's, wherever the block
/// is, and can take it again once it is back.
#[test]
fn a_block_serves_the_heap_wherever_it_is() {
    let main = r#"
struct Beside<T> { first: T, page: InlineBlock<4, 64>, last: T }

fn local(x: u32) -> u32 needs(&Heap) {
    let mut page = InlineBlock<4, 16>::new();
    let first = using<a> &mut page as p { through<a, 16, INLINE>(p, x) };
    let second = using<a> &mut page as p { through<a, 16, INLINE>(p, 2) };
    first.wrapping_add(second)
}

fn beside<T: Copy>(x: T) -> (T, u32, T) needs(&Heap) {
    let mut b = Beside { first: x, page: InlineBlock::new(), last: x };
    let r = using<a> &mut b.page as p { through<a, 64, INLINE>(p, 7) };
    (b.first, r, b.last)
}

fn boxed() -> u32 needs(&Heap, &Abort) {
    let mut b = Box::new(Beside { first: 1u32, page: InlineBlock::new(), last: 2u32 });
    let r = using<a> &mut b.get_mut().page as p { through<a, 64, INLINE>(p, 4) };
    let b = b.into_inner();
    b.first.wrapping_add(b.last).wrapping_add(r)
}

fn row() -> u32 needs(&Heap) {
    let mut row = [InlineBlock<4, 64>::new(), InlineBlock<4, 64>::new()];
    let one = using<a> &mut row[0] as p { through<a, 64, INLINE>(p, 5) };
    let two = using<a> &mut row[1] as p { through<a, 64, INLINE>(p, 6) };
    one.wrapping_add(two)
}

fn main() -> u32 needs(Heap, Abort) {
    let (a, b, c) = beside<u8>(1);
    let (d, e, f) = beside<u64>(3);
    if a == 1 && b == 7 && c == 1 && d == 3 && e == 7 && f == 3 && local(20) == 22 && boxed() == 7 && row() == 11 {
        42
    } else {
        1
    }
}
"#;
    runs(&format!("{WORD}{main}"));
}

/// A block is at a multiple of its alignment in every place a value can be.
/// `mprotect` fails unless its argument is at a page's start.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn a_block_has_the_alignment_written() {
    runs(
        r#"
use std::boxed::Box;
use std::ffi::c_void;
use std::mem::{InlineBlock, Ptr};
use std::perm::{Abort, Heap};

use "sys/mman.h" {
    trusted "mprotect(2) at the rights a page has: fails unless it is at a page's start"
    fn mprotect(p: Ptr<c_void>, size: usize, rights: i32) -> i32;
}

struct Beside<T> { first: T, page: InlineBlock<4096, 4096>, last: T }

fn on_a_page<const N: usize>(block: &mut InlineBlock<N, 4096>) -> bool {
    using<_a> block as p { mprotect(p.cast(), 1, 3) == 0 }
}

fn beside<T: Copy>(x: T) -> (bool, T, T) {
    let mut b = Beside { first: x, page: InlineBlock::new(), last: x };
    (on_a_page(&mut b.page), b.first, b.last)
}

fn boxed() -> bool needs(&Heap, &Abort) {
    let mut b = Box::new(Beside { first: 1u8, page: InlineBlock::new(), last: 2u8 });
    let on = on_a_page(&mut b.get_mut().page);
    let b = b.into_inner();
    on && b.first == 1 && b.last == 2
}

fn row() -> bool {
    let mut row = [InlineBlock<1, 4096>::new(), InlineBlock<1, 4096>::new(), InlineBlock<1, 4096>::new()];
    on_a_page(&mut row[0]) && on_a_page(&mut row[1]) && on_a_page(&mut row[2])
}

fn sizes() -> bool {
    let mut small = InlineBlock<1, 4096>::new();
    let mut over = InlineBlock<4097, 4096>::new();
    let mut large = InlineBlock<{1 << 20}, 4096>::new();
    on_a_page(&mut small) && on_a_page(&mut over) && on_a_page(&mut large)
}

fn main() -> u32 needs(Heap, Abort) {
    let (a, one, two) = beside<u8>(7);
    let (b, three, four) = beside<u64>(9);
    if a && one == 7 && two == 7 && b && three == 9 && four == 9 && boxed() && row() && sizes() { 42 } else { 1 }
}
"#,
    );
}

/// `program` is refused with `code`, and the message says `text`.
fn refused(program: &str, code: &str, text: &str) {
    let w = Workspace::new();
    w.write("main.prvb", program);
    let out = w.run(&["check", "main.prvb"]);
    let found = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{program}\n{found}");
    assert!(
        found.contains(&format!("error[{code}]")),
        "{program}\n{found}"
    );
    assert!(found.contains(text), "{program}\n{found}");
}

/// The whole block is back at every way out of the `using` block, and the
/// place it is in is not used, moved or entered meanwhile.
#[test]
fn a_block_is_whole_again_where_its_using_block_ends() {
    let refused = |body: &str, code: &str, text: &str| {
        refused(
            &format!(
                "{WORD}\
                 fn keep<a: Loc>() needs(f: Fresh<a, 4, 16, INLINE>) {{ keep<a>() }}\n\
                 fn trade<a: Loc, b: Loc>() needs(f: Fresh<a, 4, 16, INLINE>) \
                     gives(Fresh<b, 4, 16, INLINE>) {{ loop {{}} }}\n\
                 fn main() -> u32 {{\n    \
                     let mut page = InlineBlock<4, 16>::new();\n    \
                     let mut other = InlineBlock<4, 16>::new();\n    \
                     using<a> &mut page as p {{ {body} }}\n}}"
            ),
            code,
            text,
        )
    };
    refused("let q = page; 1", "P0307", "");
    refused("using<b> &mut page as q { 1 }", "P0307", "");
    refused("keep<a>(); 1", "P0316", "this used the permission up");
    refused(
        "keep<a>(); return 1;",
        "P0316",
        "this used the permission up",
    );
    // another block's bytes are not this one's
    refused("using<b> &mut other as q { trade<a, b>(); 1 }", "P0311", "");
}

/// A block has at least one byte and the alignment written, and only
/// `std::inline` makes one or lends its bytes.
#[test]
fn a_block_is_made_whole() {
    for (block, code) in [
        ("InlineBlock<0, 16>::new()", "P0312"),
        ("InlineBlock<4, 0>::new()", "P0312"),
        ("InlineBlock<4, 12>::new()", "P0312"),
        ("InlineBlock<4, { 1 << 29 }>::new()", "P0312"),
        ("InlineBlock<4, 16> { bytes: 1, fits: _ }", "P0204"),
        ("std::inline::enter_inline(&mut b)", "P0102"),
    ] {
        refused(
            &format!(
                "{WORD}fn made(b: &mut InlineBlock<4, 16>) {{ let _x = {block}; }}\n\
                 fn main() {{}}"
            ),
            code,
            "",
        );
    }
}

/// No allocator takes a block's bytes: nothing shows that `INLINE` is the
/// name of one, and a C declaration cannot take them for its own.
#[test]
fn a_block_goes_back_to_no_allocator() {
    for origin in ["std::alloc::SYS", "AllocId::named(0)", "AllocId::named(1)"] {
        let same = format!("fn same() -> @(INLINE === {origin}) {{ _ }}\nfn main() {{}}");
        refused(&format!("{WORD}{same}"), "P0312", "");
    }
    let free = "use \"pool.h\" {\n    trusted \"takes back any block\"\n    \
                fn pool_free<a: Loc>(p: Ptr<u8>, f: Fresh<a, 4, 16, INLINE>);\n}\n\
                fn main() {}";
    refused(&format!("{WORD}{free}"), "P0290", "an `InlineBlock`");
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
