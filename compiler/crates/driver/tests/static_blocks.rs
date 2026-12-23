//! The bytes of a `static mut` (`static.mut.block`), on every backend.

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::runs;
use workspace::Workspace;

/// The Heap takes a static's block as it takes any allocator's, and a block
/// that is out is not given out again until it is back.
#[test]
fn a_block_serves_the_heap_and_goes_back() {
    runs(
        r#"
use foundation::corp::{AllocId, Fresh};
use foundation::logical::{trans, Nat};
use foundation::mem::{is_pow2, layout_align, Loc};
use std::heap::{init, take, Bytes};
use std::mem::{Ptr, StaticBlock};
use std::perm::{Globals, Heap};

static mut WORD: StaticBlock<4, 16> = StaticBlock::uninit();

// Writes `x` in a block of one word and reads it back.
fn through<a: Loc, al: Nat, from: AllocId>(p: Ptr<u8>, block: Fresh<a, 4, al, from>, x: u32)
    -> (r: u32, back: Fresh<a, 4, al, from>)
    needs(&Heap, at: @(p.loc() === a), @(is_pow2(al)), @(layout_align<u32>() <= al))
{
    let (bytes, ticket) = Heap::adopt(p, block);
    let (cell, spent) = bytes.into_grant<u32>();
    let q: Ptr<u32> = p.cast();
    let there: @(q.loc() === a) = trans(_, at);
    let (r, empty) = take(q, init(q, cell, x));
    let receipt = snap!(ticket);
    let (held, owner, back) = Heap::release(Bytes::from_grant(empty, spent), ticket);
    let aligned: @(held === receipt.align()) = _;
    let named: @(owner === receipt.issuer()) = _;
    (r, back by (trans(aligned, _), trans(named, _)))
}

fn word(x: u32) -> u32 needs(&Globals, &Heap) {
    match WORD.acquire() {
        None => 0,
        Some((_a, p, block, _at)) => {
            let taken = match WORD.acquire() {
                None => true,
                Some((_b, q, other, _at)) => { WORD.release(q, other); false }
            };
            let (r, block) = through(p, block, x);
            WORD.release(p, block);
            if taken { r } else { 0 }
        }
    }
}

fn main() -> u32 needs(Globals, Heap) {
    let first = word(20);
    let again = word(22);
    if first == 20 && again == 22 { 42 } else { 1 }
}
"#,
    );
}

/// The program has every byte of a block, at the alignment written.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn a_block_has_the_size_and_the_alignment_written() {
    runs(
        r#"
use foundation::corp::Fresh;
use foundation::logical::trans;
use foundation::mem::Loc;
use std::ffi::c_void;
use std::mem::{Ptr, StaticBlock};
use std::perm::Globals;

static mut SMALL: StaticBlock<1, 1> = StaticBlock::uninit();
static mut PAGES: StaticBlock<{1 << 20}, 4096> = StaticBlock::uninit();

use "string.h" {
    trusted "memset(3), on a block the caller holds"
    fn memset<a: Loc>(p: Ptr<c_void>, byte: i32, count: usize, block: &Fresh<a, {1 << 20}, 4096, {PAGES.id()}>) -> Ptr<c_void>
        needs(@(p.loc() === a), @(count <= 1 << 20));
}
use "sys/mman.h" {
    trusted "mprotect(2) at the rights a page has: fails unless it is at a page's start"
    fn mprotect(p: Ptr<c_void>, size: usize, rights: i32) -> i32;
}

fn main() -> u32 needs(Globals) {
    match PAGES.acquire() {
        None => 1,
        Some((a, p, block, at)) => {
            let base: @(p.loc() === a) = _;
            let q: Ptr<c_void> = p.cast();
            let there: @(q.loc() === a) = trans(_, base);
            memset(q, 1, 1 << 20, &block);
            let aligned = mprotect(q, 1 << 20, 3) == 0;
            PAGES.release(p, block);
            if aligned { 42 } else { 2 }
        }
    }
}
"#,
    );
}

/// A block is an argument like another, by reference, at any size, and a
/// contract may say which static it goes back to.
#[test]
fn a_function_takes_a_block_by_reference() {
    runs(
        r#"
use foundation::corp::{AllocId, Fresh};
use foundation::logical::Nat;
use foundation::mem::Loc;
use std::mem::{Ptr, StaticBlock};
use std::perm::Globals;

static mut FIRST: StaticBlock<64, 16> = StaticBlock::uninit();
static mut SECOND: StaticBlock<{16 * 1024}, {8 + 8}> = StaticBlock::uninit();

fn is_free<n: Nat, al: Nat>(b: &StaticBlock<n, al>) -> bool needs(&Globals) {
    match b.acquire() {
        None => false,
        Some((_a, p, block, _at)) => { b.release(p, block); true }
    }
}

fn give_back<a: Loc>(p: Ptr<u8>, block: Fresh<a, {16 * 1024}, 16, {SECOND.id()}>) needs(@(p.loc() === a)) {
    SECOND.release(p, block)
}

fn keep<a: Loc, n: Nat, al: Nat, from: AllocId>(block: Fresh<a, n, al, from>) -> Fresh<a, n, al, from> { block }

fn main() -> u32 needs(Globals) {
    match SECOND.acquire() {
        None => 1,
        Some((_a, p, block, _at)) => {
            let block = keep(block);
            let apart = is_free(&FIRST) && !is_free(&SECOND);
            give_back(p, block);
            if apart && is_free(&SECOND) { 42 } else { 2 }
        }
    }
}
"#,
    );
}

/// A contract reads an immutable static of a scalar type as its value.
#[test]
fn a_contract_names_a_static_by_its_value() {
    runs(
        r#"
static LIMIT: u32 = 42;
static LOW: i32 = -7;
static ON: bool = true;

fn limit() -> (r: u32) gives(@(r === LIMIT)) { LIMIT }
fn low() -> (r: i32) gives(@(r === LOW)) { LOW }
fn known() -> @(LIMIT === 42 && ON === true) { _ }

fn main() -> u32 {
    let r = limit();
    let is: @(r === 42) = _;
    if low() < 0 { r } else { 1 }
}
"#,
    );
}

const FIRST: &str = "static mut FIRST: StaticBlock<64, 16> = StaticBlock::uninit();\n";
const SECOND: &str = "static mut SECOND: StaticBlock<64, 16> = StaticBlock::uninit();\n";
const MAIN: &str = "fn main() -> u32 { 0 }";

/// `program` is refused with `code`, and the message says `text`.
fn refused(program: &str, code: &str, text: &str) {
    let w = Workspace::new();
    let uses = "use std::mem::StaticBlock;\nuse std::perm::Globals;\n";
    w.write("main.prvb", format!("{uses}{program}"));
    let out = w.run(&["check", "main.prvb"]);
    let found = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{program}\n{found}");
    assert!(
        found.contains(&format!("error[{code}]")),
        "{program}\n{found}"
    );
    assert!(found.contains(text), "{program}\n{found}");
}

#[test]
fn a_block_goes_back_to_its_own_static() {
    let user = |needs: &str, some: &str| {
        format!(
            "{FIRST}{SECOND}fn main() -> u32 {needs} {{\n    \
             match FIRST.acquire() {{ None => 1, Some((_a, _p, _block, _at)) => {{ {some} 0 }} }}\n}}"
        )
    };
    let globals = "needs(Globals)";
    refused(&user(globals, "SECOND.release(_p, _block);"), "P0200", "");
    refused(&user(globals, ""), "P0311", "_block");
    refused(&user("", "FIRST.release(_p, _block);"), "P0224", "Globals");
    // nothing says whether two statics' names differ, and none needs it
    for relation in ["===", "!=="] {
        let same = format!("fn f() -> @(FIRST.id() {relation} SECOND.id()) {{ _ }}\n");
        refused(&format!("{FIRST}{SECOND}{same}{MAIN}"), "P0312", "");
    }
}

#[test]
fn a_block_stays_where_it_is_declared() {
    let uninit = "StaticBlock::uninit()";
    let block = "StaticBlock<64, 16>";
    refused(
        &format!("const B: {block} = {uninit};\n{MAIN}"),
        "P0291",
        "",
    );
    refused(
        &format!("static B: {block} = {uninit};\n{MAIN}"),
        "P0291",
        "static mut",
    );
    refused(
        &format!("fn main() -> u32 {{ let b: {block} = {uninit}; 0 }}"),
        "P0291",
        "",
    );
    for body in ["let b = FIRST;", "FIRST = SECOND;"] {
        refused(
            &format!("{FIRST}{SECOND}fn main() -> u32 {{ {body} 0 }}"),
            "P0308",
            "",
        );
    }
    for body in ["let p = FIRST.bytes;", "let b = FIRST.reserve();"] {
        refused(
            &format!("{FIRST}fn main() -> u32 {{ {body} 0 }}"),
            "P0204",
            "",
        );
    }
}

#[test]
fn a_block_has_a_size_and_an_alignment_every_target_can_give() {
    for (size, align) in [
        ("0", "16"),
        ("64", "0"),
        ("64", "12"),
        ("64", "8192"),
        ("{1 - 1}", "1"),
        ("{1 << 63}", "1"),
    ] {
        let block =
            format!("static mut B: StaticBlock<{size}, {align}> = StaticBlock::uninit();\n");
        refused(&format!("{block}{MAIN}"), "P0291", "");
    }
}
