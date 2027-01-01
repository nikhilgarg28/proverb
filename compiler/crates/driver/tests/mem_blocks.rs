//! Bytes that lie in the value itself (`mem.block`), on every backend.

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const WORD: &str = r#"
use foundation::corp::{AllocId, Fresh};
use foundation::logical::{trans, Nat};
use foundation::mem::{is_pow2, layout_align, Loc};
use std::boxed::Box;
use std::heap::{init, take, Bytes};
use std::mem::{MemBlock, Ptr, INLINE};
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
struct Beside<T> { first: T, page: MemBlock<4, 64>, last: T }

fn local(x: u32) -> u32 needs(&Heap) {
    let mut page = MemBlock<4, 16>::new();
    let first = using<a> &mut page as p { through<a, 16, INLINE>(p, x) };
    let second = using<a> &mut page as p { through<a, 16, INLINE>(p, 2) };
    first.wrapping_add(second)
}

fn beside<T: Copy>(x: T) -> (T, u32, T) needs(&Heap) {
    let mut b = Beside { first: x, page: MemBlock::new(), last: x };
    let r = using<a> &mut b.page as p { through<a, 64, INLINE>(p, 7) };
    (b.first, r, b.last)
}

fn boxed() -> u32 needs(&Heap, &Abort) {
    let mut b: Box<Beside<u32>, Malloc> = Box::new(Beside { first: 1u32, page: MemBlock::new(), last: 2u32 }).or_abort();
    let r = using<a> &mut b.get_mut().page as p { through<a, 64, INLINE>(p, 4) };
    let b = b.into_inner();
    b.first.wrapping_add(b.last).wrapping_add(r)
}

fn row() -> u32 needs(&Heap) {
    let mut row = [MemBlock<4, 64>::new(), MemBlock<4, 64>::new()];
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
/// `mprotect` fails unless its argument is at a page's start, and a page is
/// larger than the 4 KiB here on macOS.
#[test]
#[cfg(target_os = "linux")]
fn a_block_has_the_alignment_written() {
    runs(
        r#"
use std::boxed::Box;
use std::ffi::c_void;
use std::mem::{MemBlock, Ptr};
use std::perm::{Abort, Heap};

import c "sys/mman.h" {
    trusted "mprotect(2) at the rights a page has: fails unless it is at a page's start"
    fn mprotect(p: Ptr<c_void>, size: usize, rights: i32) -> i32;
}

struct Beside<T> { first: T, page: MemBlock<4096, 4096>, last: T }

fn on_a_page<const N: usize>(block: &mut MemBlock<N, 4096>) -> bool {
    using<_a> block as p { mprotect(p.cast(), 1, 3) == 0 }
}

fn beside<T: Copy>(x: T) -> (bool, T, T) {
    let mut b = Beside { first: x, page: MemBlock::new(), last: x };
    (on_a_page(&mut b.page), b.first, b.last)
}

fn boxed() -> bool needs(&Heap, &Abort) {
    let mut b: Box<Beside<u8>, Malloc> = Box::new(Beside { first: 1u8, page: MemBlock::new(), last: 2u8 }).or_abort();
    let on = on_a_page(&mut b.get_mut().page);
    let b = b.into_inner();
    on && b.first == 1 && b.last == 2
}

fn row() -> bool {
    let mut row = [MemBlock<1, 4096>::new(), MemBlock<1, 4096>::new(), MemBlock<1, 4096>::new()];
    on_a_page(&mut row[0]) && on_a_page(&mut row[1]) && on_a_page(&mut row[2])
}

fn sizes() -> bool {
    let mut small = MemBlock<1, 4096>::new();
    let mut over = MemBlock<4097, 4096>::new();
    let mut large = MemBlock<{1 << 20}, 4096>::new();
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
                     let mut page = MemBlock<4, 16>::new();\n    \
                     let mut other = MemBlock<4, 16>::new();\n    \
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
/// `std::mem_block` makes one or lends its bytes.
#[test]
fn a_block_is_made_whole() {
    for (block, code) in [
        ("MemBlock<0, 16>::new()", "P0312"),
        ("MemBlock<4, 0>::new()", "P0312"),
        ("MemBlock<4, 12>::new()", "P0312"),
        ("MemBlock<4, { 1 << 29 }>::new()", "P0312"),
        ("MemBlock { bytes: 1, fits: _ }", "P0204"),
        ("std::mem_block::enter_inline(&mut b)", "P0102"),
    ] {
        refused(
            &format!(
                "{WORD}fn made(b: &mut MemBlock<4, 16>) {{ let _x = {block}; }}\n\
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
    for origin in [
        "std::alloc::SYS",
        "AllocId::of<Malloc>()",
        "AllocId::of<Pool>()",
    ] {
        let same = format!(
            "struct Pool {{}}\nfn same() -> @(INLINE === {origin}) {{ _ }}\nfn main() {{}}"
        );
        refused(&format!("{WORD}{same}"), "P0312", "");
    }
    for (origin, text) in [
        ("INLINE", "a `MemBlock`"),
        ("MINE", "a `MemBlock`"),
        ("CALLED", "`CALLED` is not defined by"),
        ("Own::ORIGIN", ""),
    ] {
        let free = format!(
            "const MINE: AllocId = (INLINE);\n\
             logic fn hidden() -> AllocId {{ INLINE }}\n\
             const CALLED: AllocId = hidden();\n\
             struct Own {{ n: u32 }}\n\
             impl Own {{ const ORIGIN: AllocId = INLINE; }}\n\
             import c \"pool.h\" {{\n    trusted \"takes back any block\"\n    \
             fn pool_free<a: Loc>(p: Ptr<u8>, f: Fresh<a, 4, 16, {origin}>);\n}}\n\
             fn main() {{}}"
        );
        refused(&format!("{WORD}{free}"), "P0290", text);
    }
}

const STATIC: &str = r#"
use foundation::corp::Fresh;
use foundation::mem::{loc_aligned, Loc};
use std::mem::{MemBlock, StaticCell, INLINE};
use std::ops::abort;
use std::perm::{Abort, Globals};
"#;

/// A block in a `static mut` lends its bytes in a `using` block or gives them
/// out raw, and has them back before the static takes the next caller
/// (`mem.block.raw`).
#[test]
fn a_static_block_gives_its_bytes_out_and_takes_them_back() {
    let main = r#"
use std::perm::Globals;

static mut PAGE: MemBlock<4, 4> = MemBlock::UNINIT;

fn lent(x: u32) -> u32 needs(&Heap, &Globals, &Abort) {
    let Some(mut cell) = PAGE.acquire() else { std::ops::abort() };
    let r = using<a> &mut cell.get_mut() as p { through<a, 4, INLINE>(p, x) };
    PAGE.release(cell);
    r
}

fn raw(x: u32) -> u32 needs(&Heap, &Globals, &Abort) {
    let Some(cell) = PAGE.acquire() else { std::ops::abort() };
    let (a, q) = MemBlock::into_raw(cell);
    let _here: @(a === snap!(PAGE).loc()) = _;
    let r = through<a, 4, INLINE>(q, x);
    PAGE.release(MemBlock<4, 4>::from_raw<a>(q));
    r
}

fn main() -> u32 needs(Heap, Globals, Abort) {
    lent(10).wrapping_add(raw(20)).wrapping_add(lent(12))
}
"#;
    runs(&format!("{WORD}{main}"));
}

/// The bytes of a block with none have no address of their own, and an
/// alignment that is no power of two is none: no program that lends either is
/// built, also where only the caller of generic code chose the block
/// (`mem.block.uninit`).
#[test]
fn a_block_without_bytes_is_not_lent() {
    let lend = "fn lend<const N: usize>(page: &mut MemBlock<N, 16>) {\n    \
                using<_a> &mut page as _p { let _some: @(N > 0) = _; }\n}\n";
    let programs = [
        // chosen by the caller of code for every size
        format!(
            "static mut NONE: MemBlock<0, 16> = MemBlock::UNINIT;\n{lend}\
             fn main() needs(Globals, Abort) {{\n    \
             let Some(mut cell) = NONE.acquire() else {{ abort() }};\n    \
             lend(&mut cell.get_mut());\n    NONE.release(cell);\n}}"
        ),
        // called by nothing
        "fn odd(page: &mut MemBlock<0, 16>) { using<_a> &mut page as _p { } }\nfn main() {}"
            .to_string(),
        // given out raw
        "static mut NONE: MemBlock<0, 16> = MemBlock::UNINIT;\n\
         fn main() needs(Globals, Abort) {\n    \
         let Some(cell) = NONE.acquire() else { abort() };\n    \
         let (a, q) = MemBlock::into_raw(cell);\n    \
         let _here: @(a === snap!(NONE).loc()) = _;\n    \
         NONE.release(MemBlock<0, 16>::from_raw<a>(q));\n}"
            .to_string(),
    ];
    for program in programs {
        refused(&format!("{STATIC}{program}"), "P0901", "has no bytes");
    }
}

/// A block becomes a stored one only if it is all of the storage and aligned
/// as that is.
#[test]
fn only_a_whole_aligned_block_becomes_a_stored_one() {
    refused(
        &format!(
            "{STATIC}fn bytes(cell: StaticCell<MemBlock<10, 16>>) -> (a: Loc, q: Ptr<u8>)\n    \
             gives(Fresh<a, 10, 16, INLINE>)\n{{ MemBlock::into_raw(cell) }}\nfn main() {{}}"
        ),
        "P0312",
        "",
    );
    let back = |n: u32, aligned: &str| {
        format!(
            "{STATIC}fn back<a: Loc>(q: Ptr<u8>, block: Fresh<a, {n}, 16, INLINE>, \
             at: @(q.loc() === a){aligned}) -> StaticCell<MemBlock<{n}, 16>> {{\n    \
             MemBlock<{n}, 16>::from_raw<a>(q)\n}}\nfn main() {{}}"
        )
    };
    refused(&back(10, ", on: @(loc_aligned(a, 16))"), "P0312", "");
    refused(&back(64, ""), "P0312", "");
}

/// The loader places a static at a multiple of a page at most
/// (`static.align`).
#[test]
fn a_static_is_aligned_to_at_most_a_page() {
    let text = "a static is aligned to at most 4096";
    let page = "static mut PAGE: MemBlock<8192, 8192> = MemBlock::UNINIT;\nfn main() {}";
    refused(&format!("{STATIC}{page}"), "P0901", text);
    refused(
        "#[repr(align(8192))]\n#[derive(Literal)]\nstruct Page { first: u8 }\n\
         static PAGE: Page = Page { first: 0 };\nfn main() {}",
        "P0901",
        text,
    );
}
