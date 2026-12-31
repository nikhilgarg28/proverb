//! Memory that C functions give and take (`env.fresh`), on every backend.

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::runs;
use workspace::Workspace;

const LIBC: &str = r#"
use foundation::corp::{AllocId, Fresh};
use foundation::mem::Loc;
use std::ffi::c_void;
use std::mem::Ptr;

struct Libc {}
const LIBC: AllocId = AllocId::of<Libc>();

import c "stdlib.h" {
    trusted "aligned_alloc(3): size fresh bytes, or null"
    fn aligned_alloc(align: usize, size: usize)
        -> Option<(a: Loc, n: Nat, p: Ptr<c_void>, f: Fresh<a, n, 16, LIBC>, at: @(p.loc() === a && n === size))>
        needs(@(align === 16 && size > 0));
    trusted "free(3): takes back a block aligned_alloc gave"
    fn free<a: Loc, n: Nat, al: Nat>(p: Ptr<c_void>, f: Fresh<a, n, al, LIBC>)
        needs(@(p.loc() === a));
}
"#;

#[test]
fn a_c_allocator_gives_and_takes_back_fresh_blocks() {
    runs(&format!(
        "{LIBC}
fn main() -> u32 {{
    match aligned_alloc(16, 64) {{
        Some((_a, _n, p, f, at)) => {{ free(p, f); 42 }}
        None => 2,
    }}
}}"
    ));
}

/// The parts of a result keep the types the callee declares, whatever the
/// caller takes them apart with.
#[test]
fn a_fresh_block_is_taken_out_of_a_result_in_every_way() {
    runs(
        r#"
use foundation::corp::{AllocId, Fresh};
use foundation::mem::Loc;
use std::ffi::c_void;
use std::mem::Ptr;

struct Libc {}
const LIBC: AllocId = AllocId::of<Libc>();

import c "stdlib.h" {
    trusted "calloc(3), which this program assumes does not fail"
    fn calloc(count: usize, size: usize) -> (a: Loc, p: Ptr<c_void>, f: Fresh<a, 8, 16, {AllocId::of<Libc>()}>);
    trusted "malloc(3)"
    fn malloc(size: usize) -> Option<(a: Loc, p: Ptr<c_void>, f: Fresh<a, 8, 16, {AllocId::of<Libc>()}>)>;
    trusted "free(3)"
    fn free<a: Loc>(p: Ptr<c_void>, f: Fresh<a, 8, 16, LIBC>);
}

#[derive(!Discard)]
struct Block<a: Loc> { p: Ptr<c_void>, f: Fresh<a, 8, 16, {AllocId::of<Libc>()}> }

fn at_once() -> u32 { let (_a, p, f) = calloc(1, 8); free(p, f); 2 }
fn kept_whole() -> u32 { let r = calloc(1, 8); let (_a, p, f) = r; free(p, f); 3 }
fn passed_on() -> (a: Loc, n: u32, p: Ptr<c_void>, f: Fresh<a, 8, 16, LIBC>) { let (a, p, f) = calloc(1, 8); (a, 4, p, f) }
fn handed_back() -> u32 { let (_a, n, p, f) = passed_on(); free(p, f); n }
fn from_if_let() -> u32 { if let Some((_a, p, f)) = malloc(8) { free(p, f); 5 } else { 0 } }
fn from_match() -> u32 {
    let m = malloc(8);
    match m { Some((_a, p, f)) => { free(p, f); 13 } None => 0 }
}
fn from_struct() -> u32 {
    let (_a, p, f) = calloc(1, 8);
    let b = Block { p, f };
    let Block { p, f } = b;
    free(p, f);
    15
}

fn main() -> u32 {
    let whole = at_once() == 2 && kept_whole() == 3 && handed_back() == 4;
    let matched = from_if_let() == 5 && from_match() == 13 && from_struct() == 15;
    if whole && matched { 42 } else { 1 }
}
"#,
    );
}

/// `Option<Ptr<T>>` is a C pointer that may be null (`trust.layout`). An
/// enum of the program's own of the same form keeps its variants apart.
#[test]
fn an_option_of_a_pointer_is_a_nullable_c_pointer() {
    runs(
        r#"
use std::ffi::{c_char, c_void};
use std::mem::Ptr;

enum Slot { At(Ptr<c_void>), Empty }

import c "stdlib.h" {
    trusted "realloc(3): of null, malloc(3)"
    fn realloc(p: Option<Ptr<c_void>>, size: usize) -> Option<Ptr<c_void>>;
    trusted "calloc(3)"
    fn calloc(count: usize, size: usize) -> Option<Ptr<c_void>>;
    trusted "getenv(3): null for a name that is not set"
    fn getenv(name: const Ptr<c_char>) -> Option<Ptr<c_char>>;
    trusted "free(3): of null, nothing"
    fn free(p: Option<Ptr<c_void>>);
}

// eight zero bytes are the empty name, which no variable has
fn unset() -> bool {
    let Some(name) = calloc(1, 8) else { return false; };
    let found = getenv(name.cast<c_char>());
    free(Some(name));
    match found { Some(_) => false, None => true }
}

fn main() -> u32 {
    free(None);
    let mut held = Slot::Empty;
    if let Some(p) = realloc(None, 64) { held = Slot::At(p); }
    match held {
        Slot::Empty => 1,
        Slot::At(p) => {
            let Some(q) = realloc(Some(p), 128) else { return 2; };
            free(Some(q));
            if unset() { 42 } else { 3 }
        }
    }
}
"#,
    );
}

/// Generic code compiled once for every type, as dev builds do, agrees with
/// the code of one type on which enums have no tag.
#[test]
fn generic_code_reads_and_writes_nullable_pointers() {
    runs(
        r#"
use std::mem::Ptr;
use std::ffi::c_void;

import c "stdlib.h" {
    trusted "calloc(3)"
    fn calloc(count: usize, size: usize) -> Option<Ptr<c_void>>;
    trusted "free(3): of null, nothing"
    fn free(p: Option<Ptr<c_void>>);
}

struct One<T> { x: T }
struct Two<A, B> { a: A, b: B }
enum Either<A, B> { Left(A), Right(B) }
enum Slot<T> { At(T, ()), Empty }

trait Source { type Item: Copy; fn get(&self) -> Option<Self::Item>; }
struct Block { p: Ptr<c_void> }
impl Source for Block {
    type Item = Ptr<c_void>;
    fn get(&self) -> Option<Ptr<c_void>> { Some(self.p) }
}

fn some<T>(x: T) -> Option<T> { Some(x) }
fn none<T>() -> Option<T> { None }
fn is_some<T>(o: &Option<T>) -> bool { match o { Some(_) => true, None => false } }
fn one<T>(x: T) -> Option<One<T>> { Some(One { x }) }
fn left<A, B>(a: A) -> Either<A, B> { Either::Left(a) }
fn right<A, B>(b: B) -> Either<A, B> { Either::Right(b) }
fn is_left<A, B>(e: &Either<A, B>) -> bool { match e { Either::Left(_) => true, Either::Right(_) => false } }
fn pair<A, B>(a: A, b: B) -> Option<Two<A, B>> { Some(Two { a, b }) }
fn at<T>(x: T) -> Slot<T> { Slot::At(x, ()) }
fn empty<T>() -> Slot<T> { Slot::Empty }
fn full<T>(s: &Slot<T>) -> bool { match s { Slot::At(..) => true, Slot::Empty => false } }
fn again<S: Source>(s: &S) -> Option<S::Item> { match s.get() { Some(x) => Some(x), None => None } }
fn nested<T>(x: T) -> bool { let o = some<Option<T>>(some<T>(x)); match o { Some(i) => is_some<T>(&i), None => false } }

// each `match` here reads what generic code wrote
fn options(p: Ptr<c_void>) -> bool {
    let a = match some<Ptr<c_void>>(p) { Some(_) => true, None => false };
    let b = match none<Ptr<c_void>>() { Some(_) => false, None => true };
    let c = match one<Ptr<c_void>>(p) { Some(_) => true, None => false };
    let d = match some<u64>(0) { Some(n) => n == 0, None => false };
    a && b && c && d && nested<Ptr<c_void>>(p) && nested<u32>(0)
}
fn generic_reads(p: Ptr<c_void>) -> bool {
    let a: Option<Ptr<c_void>> = Some(p);
    let b: Option<Ptr<c_void>> = None;
    is_some<Ptr<c_void>>(&a) && !is_some<Ptr<c_void>>(&b)
}
fn eithers(p: Ptr<c_void>) -> bool {
    let a: Either<(), Ptr<c_void>> = left<(), Ptr<c_void>>(());
    let b: Either<(), Ptr<c_void>> = right<(), Ptr<c_void>>(p);
    let c: Either<Ptr<c_void>, ()> = left<Ptr<c_void>, ()>(p);
    let d: Either<Ptr<c_void>, ()> = right<Ptr<c_void>, ()>(());
    let e: Either<Ptr<c_void>, u32> = left<Ptr<c_void>, u32>(p);
    let written = match a { Either::Left(_) => true, Either::Right(_) => false }
        && match b { Either::Left(_) => false, Either::Right(_) => true }
        && match c { Either::Left(_) => true, Either::Right(_) => false }
        && match d { Either::Left(_) => false, Either::Right(_) => true }
        && match e { Either::Left(_) => true, Either::Right(_) => false };
    let read = is_left<(), Ptr<c_void>>(&a) && !is_left<(), Ptr<c_void>>(&b)
        && is_left<Ptr<c_void>, ()>(&c) && !is_left<Ptr<c_void>, ()>(&d) && is_left<Ptr<c_void>, u32>(&e);
    written && read
}
fn structs(p: Ptr<c_void>) -> bool {
    let a = match pair<Ptr<c_void>, ()>(p, ()) { Some(_) => true, None => false };
    let b = match pair<(), Ptr<c_void>>((), p) { Some(_) => true, None => false };
    let c = match pair<u32, Ptr<c_void>>(7, p) { Some(t) => t.a == 7, None => false };
    let d = at<Ptr<c_void>>(p);
    let e = empty<Ptr<c_void>>();
    let f = match d { Slot::At(..) => true, Slot::Empty => false } && match e { Slot::At(..) => false, Slot::Empty => true };
    a && b && c && f && full<Ptr<c_void>>(&d) && !full<Ptr<c_void>>(&e)
}

fn main() -> u32 {
    let Some(p) = calloc(1, 8) else { return 1; };
    let block = Block { p };
    let item = match again<Block>(&block) { Some(_) => true, None => false };
    let ok = options(p) && generic_reads(p) && eithers(p) && structs(p) && item;
    free(some<Ptr<c_void>>(p));
    if ok { 42 } else { 3 }
}
"#,
    );
}

/// The parts of a signature with no run-time form are no part of the C
/// prototype (`trust.import.check`); the others are.
#[test]
fn a_prototype_is_compared_by_its_run_time_parts() {
    let w = Workspace::new();
    w.write("pool.h", "void *pool_get(unsigned long n);\n");
    let source = |result: &str| {
        format!(
            "use foundation::corp::{{AllocId, Fresh}};\nuse foundation::mem::Loc;\n\
             use std::ffi::{{c_char, c_ulong, c_void}};\nuse std::mem::Ptr;\n\
             struct Pool {{}} const POOL: AllocId = AllocId::of<Pool>();\n\
             import c \"pool.h\" {{\n    trusted \"a block\"\n    fn pool_get(n: c_ulong) -> {result};\n}}\n\
             fn main() -> u32 {{ 42 }}\n"
        )
    };
    let void = "p: Ptr<c_void>, f: Fresh<a, 8, 8, POOL>";
    for (result, error) in [
        (format!("(a: Loc, {void})"), None),
        (
            format!("Option<(a: Loc, {void}, h: @(p.loc() === a))>"),
            None,
        ),
        ("(p: Option<Ptr<c_void>>)".into(), None),
        ("(p: Option<Ptr<c_char>>)".into(), Some("P0909")),
        (
            "(a: Loc, p: Ptr<c_char>, f: Fresh<a, 8, 8, POOL>)".into(),
            Some("P0909"),
        ),
        (format!("(a: Loc, {void}, n: u32)"), Some("P0300")),
        (format!("Option<Option<(a: Loc, {void})>>"), Some("P0221")),
    ] {
        w.write("main.prvb", source(&result));
        let out = w.run(&["check", "main.prvb"]);
        let text = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), error.is_none(), "{result}\n{text}");
        if let Some(code) = error {
            assert!(text.contains(&format!("error[{code}]")), "{result}\n{text}");
        }
    }
}

#[test]
fn observing_an_address_keeps_the_original_pointer() {
    runs(&format!(
        "{LIBC}
fn main() -> u32 {{
    match aligned_alloc(16, 64) {{
        Some((_a, _n, p, f, at)) => {{
            let a = p.address();
            let b = p.cast<u8>().address();
            free(p, f);
            if a == b && a != 0 && a % 16 == 0 {{ 42 }} else {{ 1 }}
        }}
        None => 2,
    }}
}}"
    ));
}

const LIVE_TAG: &str = include_str!("../../../../litmus/transmute/tagged-live.accept.prvb");

#[test]
fn a_tagged_pointer_retains_access_to_the_allocation() {
    runs(LIVE_TAG);
}

#[test]
fn a_nonempty_grant_proves_the_low_bits_are_clear() {
    runs(include_str!(
        "../../../../litmus/transmute/tagged-grants.accept.prvb"
    ));
}

#[test]
fn a_tagged_null_pointer_is_one_word() {
    runs(include_str!(
        "../../../../litmus/transmute/tagged-null.accept.prvb"
    ));
}

// Exercise other masks with the same allocation, read, write and free.
fn with_mask(mask: &str, digit: &str, clear: &str) -> String {
    let (start, rest) = LIVE_TAG.split_once("    if p.address()").unwrap();
    let (_, end) = rest.split_once("    let (stored, n)").unwrap();
    let end = end.replace("digit == 5", &format!("digit == {digit}"));
    format!(
        "{start}{clear}\n    let t: Tagged<u32, {mask}> = Tagged::new(Some(p), {digit});\n    let (stored, n){end}"
    )
}

#[test]
fn noncontiguous_pointer_tags_use_only_the_selected_bits() {
    runs(&with_mask(
        "5",
        "5",
        r#"
    let addr = p.address();
    if (addr & 5) != 0 { return (p, 0); }
    let eq: @(addr === p.addr()) = _;
    let zero: @((addr & 5) === 0) = _;
    let clear = logical::subst(eq, |a: Nat| (a & 5) === 0, zero);"#,
    ));
}

#[cfg(target_pointer_width = "64")]
#[test]
fn a_high_bit_tag_survives_a_read_and_write_through_the_recovered_pointer() {
    let bit = "9223372036854775808";
    runs(&with_mask(
        bit,
        bit,
        r#"
    if p.address() >= 9223372036854775808 { return (p, 0); }
    let clear: @(p.addr() % 18446744073709551616 < 9223372036854775808) = _;"#,
    ));
}

#[test]
fn a_union_word_exposes_a_number_or_the_address_of_a_pointer() {
    runs(include_str!(
        "../../../../litmus/layout-repr/union-pointer-bits.accept.prvb"
    ));
}

#[test]
fn a_union_reads_the_active_variant_at_a_nonzero_offset() {
    runs(include_str!(
        "../../../../litmus/layout-repr/union-array-offset.accept.prvb"
    ));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn views_and_conversions_keep_the_vectorized_word_loop() {
    // Only the view needs a word-aligned source. A conversion of a
    // four-byte array must also vectorize with byte alignment.
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"use foundation::mem::IntoBytes;

#[repr(C, align(4))]
#[derive(Copy, IntoBytes)]
struct Bytes { data: [u8; 4] }

fn direct(xs: &[u32]) -> u32 {
    let mut s = 0u32;
    for i in 0..xs.len() {
        s = s.wrapping_add(xs[i]);
    }
    s
}

fn via_view(bytes: &[Bytes]) -> u32 {
    let xs = &bytes.view<[u32]>();
    let mut s = 0u32;
    for i in 0..xs.len() {
        s = s.wrapping_add(xs[i]);
    }
    s
}

pub extern fn ordinary(seed: u32, count: u32) -> u32 {
    let n = count as usize;
    if n > 4096 { return 0; }
    let data = [seed; 4096];
    direct(&data[..n])
}

pub extern fn viewed(seed: u32, count: u32) -> u32 {
    let n = count as usize;
    if n > 4096 { return 0; }
    let data = [Bytes { data: seed.transmute<[u8; 4]>() }; 4096];
    via_view(&data[..n])
}

fn by_value(xs: &[[u8; 4]]) -> u32 {
    let mut s = 0u32;
    for i in 0..xs.len() {
        s = s.wrapping_add(xs[i].transmute<u32>());
    }
    s
}

pub extern fn converted(seed: u32, count: u32) -> u32 {
    let n = count as usize;
    if n > 4096 { return 0; }
    let data = [seed.transmute<[u8; 4]>(); 4096];
    by_value(&data[..n])
}
"#,
    );
    let out = w.run(&[
        "build",
        "main.prvb",
        "--backend=llvm",
        "--emit=llvm-ir",
        "--profile=release",
        "-o",
        "loops.ll",
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let ir = std::fs::read_to_string(w.0.join("loops.ll")).unwrap();
    // Compare the instructions, ignoring temporary names and labels.
    // Initialization also vectorizes, so require a vector sum specifically.
    let instructions = |name: &str| {
        let (_, rest) = ir.split_once(&format!("@{name}(")).unwrap();
        let (body, _) = rest.split_once("\n}").unwrap();
        assert!(body.contains("@llvm.vector.reduce.add."), "{body}");
        body.lines()
            .filter(|line| line.starts_with("  "))
            .filter_map(|line| {
                line.split_once(" = ")
                    .map_or(line, |(_, op)| op)
                    .split_whitespace()
                    .next()
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(instructions("ordinary"), instructions("viewed"));
    assert_eq!(instructions("ordinary"), instructions("converted"));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn gcc_vectorizes_the_c_store_loop_at_release_settings() {
    use std::process::Command;
    let Ok(version) = Command::new("gcc").arg("-dumpversion").output() else {
        return;
    };
    // GCC 12 enabled the vectorizer at -O2. Earlier versions and Clang
    // installed as gcc do not have this optimization contract.
    let major = String::from_utf8_lossy(&version.stdout)
        .trim()
        .split('.')
        .next()
        .and_then(|v| v.parse::<u32>().ok());
    if major.is_none_or(|v| v < 12) {
        return;
    }
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"pub fn bump(a: &mut [u32; 4096]) {
    for i in 0..4096 { a[i] = a[i].wrapping_add(1); }
}
"#,
    );
    let out = w.run(&[
        "build",
        "main.prvb",
        "--backend=c",
        "--profile=release",
        "--emit=c",
        "-o",
        "bump.c",
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    // Keep bump, a static inline function in the internal translation
    // unit. Only this loop adds words, so vectorized copies do not count.
    let out = Command::new("gcc")
        .current_dir(&w.0)
        .args([
            "-std=c11",
            "-O2",
            "-fkeep-inline-functions",
            "-S",
            "bump.c",
            "-o",
            "-",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("paddd"),
        "GCC no longer vectorizes a borrowed u32 store loop"
    );
}
