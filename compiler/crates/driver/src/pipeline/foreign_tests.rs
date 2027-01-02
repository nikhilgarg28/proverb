//! Compile callers separately: no inclusion of the generated implementation.
use proverb_erase::Linkage;
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_erase::ir::Program;
use proverb_target::Target;
use proverb_testkit::checked;
use proverb_testkit::{run_bounded, test_options};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn compile(src: &str, workers: usize) -> Program {
    let target = Target::host();
    checked::with_script(
        src,
        target,
        workers,
        |resolved, sigs| {
            let all = vec![true; resolved.world.files.len()];
            super::foreign_interface(resolved, sigs, &all, false)
                .unwrap_or_else(|e| panic!("{}", e.message))
        },
        |checked, _, foreign| {
            Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
                .unwrap()
                .collect_foreign(workers, &foreign)
                .unwrap()
        },
    )
    .unwrap()
}

const PAIR: &str =
    "#[derive(Copy)] pub extern struct ProverbPair { pub value: u32, pub flag: bool }";
const ALIASES: &str =
    "pub extern type ProverbCount = u32; pub extern type ProverbAlias = ProverbPair;";
const NESTED: &str = "
    #[derive(Copy)] extern struct Inner { value: u32 }
    #[derive(Copy)] pub extern struct ProverbOuter { inner: Inner }
    pub extern fn proverb_identity(x: ProverbOuter) -> ProverbOuter { x }
";
struct Build(PathBuf);
impl Build {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/runs")
            .join(format!(
                "foreign-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }
    fn command(&self, tool: &str, args: &[&str], name: &str, success: bool) -> Output {
        let output = run_bounded(
            Command::new(tool).args(args).current_dir(&self.0),
            30,
            &self.0,
            name,
        )
        .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{tool} {args:?}: {}\nartifacts: {}",
            String::from_utf8_lossy(&output.stderr),
            self.0.display()
        );
        output
    }
    fn cc(&self, args: &[&str], name: &str, success: bool) {
        self.command(
            &std::env::var("CC").unwrap_or("cc".into()),
            args,
            name,
            success,
        );
    }
    fn library(&self, ir: &Program) {
        self.write(
            "library.c",
            &proverb_backend_c::emit(ir, &test_options()).unwrap(),
        );
        self.write("library.h", &proverb_backend_c::header(ir).unwrap());
        // Clang also reports the `static inline` helpers without a use.
        let unused = ["-Wno-unused-function"];
        let unused = &unused[..usize::from(cfg!(target_os = "macos"))];
        let flags = [
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-O0",
            "-fPIC",
            "-c",
            "library.c",
            "-o",
            "library.o",
        ];
        self.cc(&[&flags[..], unused].concat(), "library", true);
    }
    fn native_library(&self, ir: &Program, llvm: bool) {
        let object = if llvm {
            proverb_backend_llvm::emit(
                ir,
                &test_options(),
                &proverb_backend_llvm::NativeOptions {
                    optimize: true,
                    ..Default::default()
                },
            )
            .unwrap()
            .object
        } else {
            proverb_backend_cranelift::emit(ir, &test_options(), &Default::default())
                .unwrap()
                .object
        };
        fs::write(self.0.join("library.o"), object).unwrap();
        self.write("library.h", &proverb_backend_c::header(ir).unwrap());
    }
    fn caller(&self, source: &str) {
        self.write("caller.c", source);
        self.cc(
            &[
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-c",
                "caller.c",
                "-o",
                "caller.o",
            ],
            "caller",
            true,
        );
        self.cc(&["caller.o", "library.o", "-o", "caller"], "link", true);
        self.command("./caller", &[], "run", true);
    }
}
impl Drop for Build {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
}

#[test]
fn separate_c_caller_and_shared_library_see_only_named_exports() {
    check_named_exports("c");
    check_named_exports("cranelift");
    check_named_exports("llvm");
}
fn check_named_exports(backend: &str) {
    let ir = compile(
        &format!(
            "{PAIR}
        pub extern fn proverb_identity(p: ProverbPair) -> u32 {{ p.value }}
        extern fn private_callback(p: ProverbPair) -> u32 {{ p.value }}"
        ),
        1,
    );
    let build = Build::new();
    if backend != "c" {
        build.native_library(&ir, backend == "llvm");
    } else {
        build.library(&ir);
    }
    build.caller("#include \"library.h\"\n#include \"library.h\"\nint main(void) { ProverbPair p = { .value = 42, .flag = true }; return proverb_identity(p) == 42 ? 0 : 1; }\n");
    // Check the same interface on a shared object, without a C entry main.
    build.cc(
        &["-shared", "library.o", "-o", "library.so"],
        "shared",
        true,
    );
    build.cc(
        &[
            "caller.o",
            "./library.so",
            // macOS finds it by the path it was linked with
            "-Wl,-rpath,$ORIGIN",
            "-o",
            "dynamic-caller",
        ],
        "dynamic-link",
        true,
    );
    build.command("./dynamic-caller", &[], "dynamic-run", true);
    let symbols = build.command(
        "nm",
        match cfg!(target_os = "macos") {
            true => &["-gU", "library.so"],
            false => &["-D", "--defined-only", "library.so"],
        },
        "symbols",
        true,
    );
    let names: Vec<_> = String::from_utf8_lossy(&symbols.stdout)
        .lines()
        .map(|line| line.split_whitespace().last().unwrap().to_owned())
        .collect();
    // macOS puts an underscore before every name of C.
    let underscore = if cfg!(target_os = "macos") { "_" } else { "" };
    assert_eq!(names, [format!("{underscore}proverb_identity")]);
    let id = ir
        .functions
        .iter()
        .position(|f| f.name == "example::proverb_identity")
        .unwrap();
    let internal = if backend == "c" {
        proverb_backend_c::c_function(&ir, id)
    } else {
        format!("pv_f{id}")
    };
    build.write("bad.c", &format!("#include <stdint.h>\nextern uint32_t {internal}(void);\nint main(void) {{ return (int){internal}(); }}\n"));
    build.cc(
        &["-std=c11", "bad.c", "library.o", "-o", "bad"],
        "private-link",
        false,
    );
    let header = fs::read_to_string(build.0.join("library.h")).unwrap();
    assert!(!header.contains("private_callback") && !header.contains("pv_c"));
}

/// What a C caller lends (`foreign.borrow`, `foreign.roots`): slices, texts,
/// single values and roots, with arguments in registers and on the stack.
const LENT: &str = r#"
use std::mem::Ptr;
use std::perm::{Abort, Heap};

#[derive(Copy)]
pub extern struct Point { x: i64, y: u8, tag: char }

pub extern fn sum(data: &[u8]) -> u32 {
    let mut total = 0u32;
    let mut i = 0usize;
    while i < data.len() {
        total = total.wrapping_add(data[i] as u32);
        i += 1;
    }
    total
}
pub extern fn lower_by_four(items: &mut [i16], count: &mut u32) {
    let mut i = 0usize;
    while i < items.len() {
        items[i] = items[i].wrapping_sub(4);
        i += 1;
    }
    count = 7;
}
pub extern fn last_y(all: &[Point]) -> u8 {
    if all.len() == 0 { return 255; }
    all[all.len() - 1].y
}
pub extern fn tag_of(p: &Point) -> char { p.tag }
pub extern fn move_to(p: &mut Point, x: i64) { p.x = x; }
pub extern fn text_length(name: &str) -> usize { name.len() }
pub extern fn widths(a: u8, b: i8, c: u16, d: i16, e: u64, f: i64, g: usize, h: isize) -> i64 {
    if a == 200 && b == -5 && c == 60000 && d == -300 && e == 5000000000 && f == -5000000000 && g == 3 && h == -3 { 1 } else { 0 }
}
// the first slice takes the last two registers, and the second is on the stack
pub extern fn late(a: u32, b: u32, c: u32, d: u32, x: &[u32], y: &[u32]) -> u32 {
    if x.len() == 1 && y.len() == 2 { y[1] } else { 0 }
}
// one register is left, which a slice may use for its address alone
pub extern fn split(a: u32, b: u32, c: u32, d: u32, e: u32, x: &[u32], f: u32) -> u32 {
    if x.len() == 2 && f == 9 { x[1] } else { 0 }
}
pub extern fn same(p: Ptr<Point>) -> Ptr<Point> { p }
pub extern fn at_least(t: &[u8], n: usize) needs(&Heap, &Abort) { assert(t.len() >= n); }
extern fn unnamed(_t: &[u8], int: u8) { }
pub extern fn odd_names(_t: &[u8], int: u8, x_len: u8, x: &[u8]) { }
pub extern fn again(data: &[u8]) -> u32 { sum(&data) }
#[derive(Copy)]
pub extern struct Span { start: usize, shift: isize, wide: u64, next: Ptr<usize> }
pub extern type Count = usize;
pub extern fn start_of(s: Span) -> Count { s.start }
pub extern fn sizes(n: &mut usize, all: &[usize], by: isize, at: Ptr<Ptr<isize>>, w: u64) -> &mut usize { n }
pub extern fn all_sizes(all: &[usize]) -> &[usize] { all }
"#;

#[test]
fn c_callers_lend_slices_texts_values_and_roots() {
    let ir = compile(LENT, 1);
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend != "c" {
            build.native_library(&ir, backend == "llvm");
        } else {
            build.library(&ir);
        }
        build.caller(
            r#"#include "library.h"
#include <string.h>
int main(int argc, char **argv) {
  const uint8_t bytes[] = {1, 2, 250};
  if (sum(bytes, 3) != 253 || sum(NULL, 0) != 0 || sum(bytes, 0) != 0 || again(bytes, 2) != 3) return 1;
  int16_t items[] = {3, -4, 5};
  uint32_t count = 0;
  lower_by_four(items, 2, &count);
  if (items[0] != -1 || items[1] != -8 || items[2] != 5 || count != 7) return 2;
  Point ps[] = {{.x = 1, .y = 2, .tag = 'a'}, {.x = 3, .y = 4, .tag = 0x1F600}};
  if (last_y(ps, 2) != 4 || last_y(NULL, 0) != 255 || tag_of(&ps[1]) != 0x1F600) return 3;
  move_to(&ps[0], -9);
  if (ps[0].x != -9 || ps[0].y != 2 || same(ps) != ps) return 4;
  if (text_length("four", 4) != 4) return 5;
  if (widths(200, -5, 60000, -300, 5000000000u, -5000000000, 3, -3) != 1) return 6;
  const uint32_t one[] = {10}, two[] = {20, 21};
  if (late(1, 2, 3, 4, one, 1, two, 2) != 21) return 7;
  if (split(1, 2, 3, 4, 5, two, 2, 9) != 21) return 8;
  size_t n = 7;
  const size_t all[] = {1, 2};
  ptrdiff_t by = -1, *at = &by;
  Span span = {.start = 5, .shift = -1, .wide = 9, .next = &n};
  if (start_of(span) != 5 || sizes(&n, all, 2, by, &at, 1) != &n || all_sizes(all, 2).ptr != all) return 9;
  at_least(bytes, 3, 3);
  odd_names(bytes, 3, 0, 0, bytes, 3);
  if (argc > 1 && !strcmp(argv[1], "short")) at_least(bytes, 3, 4);
  if (argc > 1 && !strcmp(argv[1], "long")) sum(bytes, (size_t)PTRDIFF_MAX + 1);
  if (argc > 1 && !strcmp(argv[1], "wide")) lower_by_four(items, (size_t)PTRDIFF_MAX / 2 + 1, &count);
  return 0;
}
"#,
        );
        for (how, why) in [
            ("short", "proverb: explicit abort"),
            ("long", "proverb: a slice from foreign code has more bytes"),
            ("wide", "proverb: a slice from foreign code has more bytes"),
        ] {
            let out = build.command("./caller", &[how], how, false);
            let text = String::from_utf8_lossy(&out.stderr);
            assert!(text.contains(why), "{backend} {how}: {text}");
        }
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        for line in [
            "uint32_t sum(const uint8_t *data, size_t data_len);",
            "void lower_by_four(int16_t *items, size_t items_len, uint32_t *count);",
            "uint8_t last_y(const Point *all, size_t all_len);",
            "void move_to(Point *p, int64_t x);",
            "size_t text_length(const char *name, size_t name_len);",
            "Point *same(Point *p);",
            "void at_least(const uint8_t *t, size_t t_len, size_t n);",
            "  size_t start;\n  ptrdiff_t shift;",
            "  size_t *next;",
            "typedef size_t Count;",
            "size_t *sizes(size_t *n, const size_t *all, size_t all_len, ptrdiff_t by, ptrdiff_t **at, uint64_t w);",
            "typedef struct Slice_usize { const size_t *ptr; size_t len; } Slice_usize;",
            "void odd_names(const uint8_t *t, size_t t_len, uint8_t int_, uint8_t x_len, const uint8_t *x_, size_t x__len);",
        ] {
            assert!(header.contains(line), "{line}\n{header}");
        }
        assert!(!header.contains("unnamed"));
        for compiler in ["c", "c++"] {
            let standard = if compiler == "c" {
                "-std=c11"
            } else {
                "-std=c++17"
            };
            build.cc(
                &[
                    "-x",
                    compiler,
                    standard,
                    "-Wall",
                    "-Werror",
                    "-fsyntax-only",
                    "library.h",
                ],
                "header",
                true,
            );
        }
    }
}

/// Functions that C hands over (`foreign.callback.type`), and calls to them.
const HANDED: &str = r#"
pub struct Thing { x: u32 }
#[derive(Copy)]
pub extern struct Small { a: u8, b: u32 }
#[derive(Copy)]
pub extern struct Large { a: u64, b: u64, c: u32 }
pub struct Empty {}
#[derive(Copy)]
pub extern struct Order { less: extern fn(u32, u32) -> bool }

pub extern fn smaller(a: u32, b: u32, less: extern fn(u32, u32) -> bool) -> u32 {
    if less(a, b) { a } else { b }
}
pub extern fn least(o: Order, a: u32, b: u32, c: u32) -> u32 {
    let less = o.less;
    let d = if less(a, b) { a } else { b };
    if less(d, c) { d } else { c }
}
pub extern fn lend(n: &mut u32, f: extern fn(&mut u32, &u32, i8) -> i16) -> i16 {
    let more = 5u32;
    f(&mut n, &more, -3)
}
pub extern fn texts(all: &[u16], name: &str, f: extern fn(&[u16], &str) -> usize) -> usize {
    f(&all, &name)
}
pub extern fn values(s: Small, l: Large, f: extern fn(u8, Small, Large, char) -> Large) -> Large {
    f(200, s, l, 'x')
}
pub extern fn small(s: Small, f: extern fn(Small) -> Small) -> Small { f(s) }
pub extern fn nothing(f: extern fn()) { f() }
extern fn on_empty(_e: &mut Empty, x: u32) -> u32 { x }
fn run(f: extern fn(&mut Empty, u32) -> u32, x: u32) -> u32 { let mut e = Empty {}; f(&mut e, x) }
pub extern fn own(x: u32) -> u32 { run(on_empty, x) }
fn times<C>(ctx: &mut C, n: u32, f: extern fn(&mut C, u32) -> u32) -> u32 {
    let mut i = 0u32;
    let mut last = 0u32;
    while i < n { last = f(&mut ctx, i); i = i.wrapping_add(1); }
    last
}
pub extern fn count(n: &mut u32, f: extern fn(&mut u32, u32) -> u32) -> u32 { times(&mut n, 3, f) }
"#;

#[test]
fn c_callers_hand_over_functions() {
    let ir = compile(HANDED, 1);
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend == "c" {
            build.library(&ir);
        } else {
            build.native_library(&ir, backend == "llvm");
        }
        build.caller(
            r#"#include "library.h"
#include <string.h>
static bool less(uint32_t a, uint32_t b) { return a < b; }
static bool more(uint32_t a, uint32_t b) { return a > b; }
static int16_t add(void *n, const void *by, int8_t x) { *(uint32_t *)n += *(const uint32_t *)by; return (int16_t)(x * 100); }
static size_t text(const uint16_t *all, size_t n, const char *name, size_t len) {
  return all && name && n == 2 && all[1] == 7 && len == 3 && !memcmp(name, "abc", 3) ? 11 : n + len;
}
static Large large(uint8_t k, Small s, Large l, uint32_t c) {
  return (Large){l.a + k, l.b + s.b + s.a, l.c + c};
}
static Small turn(Small s) { return (Small){(uint8_t)(s.a + 1), s.b * 2}; }
static int called;
static void call(void) { called++; }
static uint32_t each(void *ctx, uint32_t i) { uint32_t *n = ctx; *n += i + 1; return *n; }
int main(void) {
  if (smaller(3, 4, less) != 3 || smaller(3, 4, more) != 4) return 1;
  if (least((Order){less}, 5, 2, 9) != 2 || least((Order){more}, 5, 2, 9) != 9) return 2;
  uint32_t n = 1;
  if (lend(&n, add) != -300 || n != 6) return 3;
  const uint16_t all[] = {6, 7};
  if (texts(all, 2, "abc", 3, text) != 11 || texts(NULL, 0, NULL, 0, text) != 0) return 4;
  Large l = values((Small){1, 2}, (Large){1000, 2000, 3}, large);
  if (l.a != 1200 || l.b != 2003 || l.c != 123) return 5;
  Small s = small((Small){255, 21}, turn);
  if (s.a != 0 || s.b != 42) return 6;
  nothing(call);
  if (called != 1 || own(77) != 77) return 7;
  if (count(&n, each) != 12 || n != 12) return 8;
  return 0;
}
"#,
        );
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        for line in [
            "uint32_t smaller(uint32_t a, uint32_t b, bool (*less)(uint32_t, uint32_t));",
            "int16_t lend(uint32_t *n, int16_t (*f)(void *, const void *, int8_t));",
            "size_t (*f)(const uint16_t *, size_t, const char *, size_t));",
            "void nothing(void (*f)(void));",
            "  bool (*less)(uint32_t, uint32_t);",
        ] {
            assert!(header.contains(line), "{line}\n{header}");
        }
    }
}

/// Text as C writes it (`foreign.borrow.text`): one pointer to its first byte.
const C_TEXT: &str = r#"
use std::ffi::{CStr, c_string};

fn size(b: &[u8]) -> usize { b.len() }
fn first(b: &[u8]) -> u8 { if b.len() > 0 { b[0] } else { 1 } }

// counts the zero too
pub extern fn text_size(s: &CStr) -> usize { size(&s.to_bytes()) }
pub extern fn text_first(s: &CStr) -> u8 { first(&s.to_bytes()) }
pub extern fn text_same(s: &CStr) -> &CStr { s }
pub extern fn text_again(s: &CStr) -> &CStr { CStr::from_bytes(&s.to_bytes()) }
"#;

#[test]
fn c_strings_cross_as_one_pointer() {
    let ir = compile(C_TEXT, 1);
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend != "c" {
            build.native_library(&ir, backend == "llvm");
        } else {
            build.library(&ir);
        }
        build.caller(
            r#"#include "library.h"
int main(void) {
  // not UTF-8, and more after the zero
  const char text[] = "a\xff\0rest";
  if (text_size(text) != 3 || text_size("") != 1) return 1;
  if (text_first(text) != 'a' || text_first("") != 0) return 2;
  if (text_same(text) != text || text_again(text) != text) return 3;
  return 0;
}
"#,
        );
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        for line in [
            "size_t text_size(const char *s);",
            "const char *text_same(const char *s);",
        ] {
            assert!(header.contains(line), "{line}\n{header}");
        }
    }
}

/// What a C caller gets back (`foreign.borrow.result`), and Proverb objects
/// that it holds without looking inside (`foreign.object`).
const LENT_BACK: &str = r#"
use std::mem::Ptr;

#[derive(Copy)]
pub extern struct Point { x: i64, y: u8 }
pub struct Table { first: u32, uses: u32, at: Point, inner: Inner }
pub struct Inner { depth: u16 }
pub struct Nothing { }
pub enum State { Idle, Busy(u32) }

pub extern fn first_of(t: &Table) -> &u32 { t.first }
pub extern fn uses_of(t: &mut Table) -> &mut u32 { t.uses }
pub extern fn at_of(t: &Table) -> &Point { t.at }
pub extern fn inner_of(t: &Table) -> &Inner { t.inner }
pub extern fn inner_to_change(t: &mut Table) -> &mut Inner { t.inner }
pub extern fn depth_of(i: &Inner) -> u16 { i.depth }
pub extern fn deepen(i: &mut Inner) { i.depth = 9; }
pub extern fn all_of(data: &[u8]) -> &[u8] { data }
pub extern fn all_to_change(data: &mut [i16]) -> &mut [i16] { data }
pub extern fn points(a: u8, b: u8, c: u8, d: u8, all: &[Point]) -> &[Point] { all }
pub extern fn addresses(all: &[Ptr<Point>]) -> &[Ptr<Point>] { all }
pub extern fn name_of(name: &str) -> &str { name }
pub extern fn is_busy(s: &State) -> bool { match s { State::Idle => false, State::Busy(_) => true } }
// an object without bytes is still an address to C
pub extern fn after_nothing(n: &Nothing, x: u32) -> u32 { x }
pub extern fn same_as_first(t: &Table) -> (out: &u32) gives(@(out === t.first)) { t.first }
pub extern fn read_through(t: &Table) -> u32 { first_of(&t) }
"#;

#[test]
fn c_callers_get_borrows_back_and_hold_objects() {
    let ir = compile(LENT_BACK, 1);
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend != "c" {
            build.native_library(&ir, backend == "llvm");
        } else {
            build.library(&ir);
        }
        build.caller(
            r#"#include "library.h"
#include <string.h>
int main(void) {
  // what a `Table` looks like is Proverb's own business; the test finds the
  // fields through their accessors, and the bytes only have to be initialized
  _Alignas(16) unsigned char room[256] = {0};
  struct Table *t = (struct Table *)room;
  uint32_t *uses = uses_of(t);
  *uses = 41;
  if (*uses_of(t) != 41 || *first_of(t) != 0 || read_through(t) != 0) return 1;
  *(uint32_t *)first_of(t) = 7;
  if (*same_as_first(t) != 7 || read_through(t) != 7 || at_of(t)->x != 0) return 2;
  deepen(inner_to_change(t));
  if (depth_of(inner_of(t)) != 9) return 3;
  const uint8_t bytes[] = {1, 2, 250};
  Slice_u8 b = all_of(bytes, 3);
  if (b.ptr != bytes || b.len != 3) return 4;
  b = all_of(NULL, 0);
  if (!b.ptr || b.len) return 5;
  int16_t items[] = {3, -4, 5};
  SliceMut_i16 m = all_to_change(items, 2);
  m.ptr[1] = 6;
  if (m.len != 2 || items[1] != 6) return 6;
  Point ps[] = {{.x = 1, .y = 2}, {.x = 3, .y = 4}};
  Slice_Point p = points(1, 2, 3, 4, ps, 2);
  if (p.ptr != ps || p.len != 2) return 7;
  Point *to[] = {&ps[1]};
  Slice_Ptr_Point a = addresses(to, 1);
  if (a.ptr[0] != &ps[1] || a.len != 1) return 8;
  Str name = name_of("four", 4);
  if (name.len != 4 || memcmp(name.ptr, "four", 4)) return 9;
  if (after_nothing((const struct Nothing *)room, 5) != 5) return 10;
  return 0;
}
"#,
        );
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        for line in [
            "struct Table;",
            "const uint32_t *first_of(const struct Table *t);",
            "uint32_t *uses_of(struct Table *t);",
            "const Point *at_of(const struct Table *t);",
            "const struct Inner *inner_of(const struct Table *t);",
            "typedef struct Slice_u8 { const uint8_t *ptr; size_t len; } Slice_u8;",
            "typedef struct SliceMut_i16 { int16_t *ptr; size_t len; } SliceMut_i16;",
            "typedef struct Slice_Point { const Point *ptr; size_t len; } Slice_Point;",
            "typedef struct Str { const char *ptr; size_t len; } Str;",
            "Slice_u8 all_of(const uint8_t *data, size_t data_len);",
            "bool is_busy(const struct State *s);",
            "uint32_t after_nothing(const struct Nothing *n, uint32_t x);",
        ] {
            assert!(header.contains(line), "{line}\n{header}");
        }
        // two packages may both define the views of built-in types
        fs::write(
            build.0.join("both.h"),
            format!(
                "{header}\n#ifndef PROVERB_Slice_u8\n#error unguarded\n#endif\n#ifdef PROVERB_Slice_Point\n#error guarded\n#endif\n"
            ),
        )
        .unwrap();
        for (language, standard) in [("c", "-std=c11"), ("c++", "-std=c++17")] {
            build.cc(
                &[
                    "-x",
                    language,
                    standard,
                    "-Wall",
                    "-Werror",
                    "-fsyntax-only",
                    "both.h",
                ],
                "header",
                true,
            );
        }
    }
}

const OWNED: &str = r#"
use std::boxed::Box;
use std::perm::{Abort, Heap};
pub struct Parser { depth: u32, seen: usize }
pub enum Mode { Fast, Slow(u64) }
#[derive(Copy)] pub extern struct Point { pub x: u32, pub y: u32 }
pub extern fn parser_new(depth: u32) -> Box<Parser, Malloc> needs(&Heap, &Abort) {
    Box::new(Parser { depth, seen: 0 }).or_abort()
}
pub extern fn parser_feed(p: &mut Parser, text: &[u8]) -> usize { p.seen = text.len(); p.seen }
pub extern fn parser_free(p: Box<Parser, Malloc>) -> u32 { p.into_inner().depth }
pub extern fn parser_try(ok: bool) -> Option<Box<Parser, Malloc>> needs(&Heap, &Abort) {
    if ok { Some(Box::new(Parser { depth: 7, seen: 0 }).or_abort()) } else { None }
}
pub extern fn parser_drop(p: Option<Box<Parser, Malloc>>) -> u32 {
    match p { Some(b) => { b.into_inner().depth } None => { 0 } }
}
pub extern fn point_new(x: u32) -> Box<Point, Malloc> needs(&Heap, &Abort) { Box::new(Point { x, y: 1 }).or_abort() }
pub extern fn point_free(p: Box<Point, Malloc>) -> u32 { p.into_inner().x }
pub extern fn mode_new() -> Box<Mode, Malloc> needs(&Heap, &Abort) { Box::new(Mode::Slow(3)).or_abort() }
pub extern fn mode_free(m: Box<Mode, Malloc>) -> u64 {
    match m.into_inner() { Mode::Fast => { 0 } Mode::Slow(n) => { n } }
}
fn put(x: u32) -> Box<Point, Malloc> needs(own: Heap, &Abort) { Box::new(Point { x, y: 2 }).or_abort() }
pub extern fn point_put(x: u32) -> Box<Point, Malloc> needs(Heap, &Abort) { put(x) }
pub extern fn same_address(p: Option<Ptr<Point>>) -> Option<Ptr<Point>> { p }
pub extern fn has_address(p: Option<Ptr<u8>>) -> bool {
    match p { Some(_) => { true } None => { false } }
}
"#;

#[test]
fn c_callers_own_objects_of_proverb() {
    let ir = compile(OWNED, 1);
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend != "c" {
            build.native_library(&ir, backend == "llvm");
        } else {
            build.library(&ir);
        }
        build.caller(
            r#"#include "library.h"
int main(void) {
  struct Parser *p = parser_new(9);
  if (parser_feed(p, (const uint8_t *)"text", 4) != 4) return 1;
  if (parser_free(p) != 9) return 2;
  if (parser_try(false) || parser_drop(NULL) != 0) return 3;
  p = parser_try(true);
  if (!p || parser_drop(p) != 7) return 4;
  Point *at = point_new(5);
  if (at->x != 5 || at->y != 1) return 5;
  at->x = 6;
  if (same_address(at) != at || same_address(NULL)) return 6;
  if (point_free(at) != 6) return 7;
  if (mode_free(mode_new()) != 3) return 8;
  // each call has a `Heap` of its own
  Point *one = point_put(1), *two = point_put(2);
  if (one->x != 1 || two->y != 2 || point_free(one) + point_free(two) != 3) return 10;
  uint8_t byte = 0;
  if (!has_address(&byte) || has_address(NULL)) return 9;
  return 0;
}
"#,
        );
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        for line in [
            "struct Parser;",
            "struct Parser *parser_new(uint32_t depth);",
            "uint32_t parser_free(struct Parser *p);",
            "struct Parser *parser_try(bool ok);",
            "uint32_t parser_drop(struct Parser *p);",
            "Point *point_new(uint32_t x);",
            "Point *point_put(uint32_t x);",
            "uint64_t mode_free(struct Mode *m);",
            "Point *same_address(Point *p);",
        ] {
            assert!(header.contains(line), "{line}\n{header}");
        }
    }
}

#[test]
fn standalone_types_aliases_and_private_nested_layouts_are_usable() {
    let build = Build::new();
    build.library(&compile(&format!("{PAIR} {ALIASES}"), 1));
    build.caller("#include \"library.h\"\nint main(void) { ProverbCount n = 42; ProverbAlias p = { .value = n, .flag = true }; return p.value == 42 && p.flag ? 0 : 1; }\n");
    let other_header = fs::read_to_string(build.0.join("library.h")).unwrap();
    let build = Build::new();
    build.write("other.h", &other_header);
    build.library(&compile(NESTED, 1));
    build.caller("#include \"other.h\"\n#include \"library.h\"\nint main(void) { ProverbAlias extra = { .value = 42, .flag = true }; (void)extra; ProverbOuter x = { .inner = { .value = 42 } }; ProverbOuter y = proverb_identity(x); return y.inner.value == 42 ? 0 : 1; }\n");
}

#[test]
fn void_results_have_c_void_prototypes() {
    let build = Build::new();
    build.library(&compile("pub extern fn proverb_identity() {}", 1));
    build.caller("#include \"library.h\"\nint main(void) { void (*f)(void) = proverb_identity; f(); return 0; }\n");
}

#[test]
fn original_contract_is_checked_before_building_the_test_entry() {
    checked::with_program(
        "fn main() needs(@(true)) {}",
        Target::host(),
        |checked, name| {
            let sig = &checked
                .program()
                .fns
                .iter()
                .find(|(n, _)| *n == name)
                .unwrap()
                .1;
            let err = proverb_codegen::validate_entry_roots(sig, "a test entry").unwrap_err();
            assert!(
                err.contains("must have no arguments, logical requirements"),
                "{err}"
            );
        },
    )
    .unwrap();
}

#[test]
fn public_names_are_validated_before_insertion_in_c() {
    let mut ir = compile("pub extern fn proverb_identity(x: u32) -> u32 { x }", 1);
    for name in [
        "x); abort();",
        "malloc",
        "memcpy",
        "memmove",
        "memset",
        "pv_f0",
        "_Reserved",
        "bool",
    ] {
        ir.functions
            .iter_mut()
            .find(|f| f.name == "example::proverb_identity")
            .unwrap()
            .linkage = Linkage::Export(name.into());
        assert!(
            proverb_backend_c::emit(&ir, &test_options())
                .unwrap_err()
                .contains("C identifier")
        );
        assert!(proverb_backend_c::header(&ir).is_err());
        assert!(
            proverb_backend_cranelift::emit(&ir, &test_options(), &Default::default()).is_err()
        );
    }
}

#[test]
fn source_qualifications_survive_elaboration_to_the_separate_c_interface() {
    let source = include_str!("../../tests/elab-ui/extern/app/main.prvb");
    checked::with_script(
        source,
        Target::host(),
        1,
        |_, _| (),
        |checked, _, ()| {
            let ordinary = checked
                .program()
                .structs
                .iter()
                .find(|d| d.name == "example::Ordinary")
                .unwrap();
            assert!(!ordinary.c_abi);
        },
    )
    .unwrap();
    let p = &compile(source, 1);
    assert_eq!(p, &compile(source, 8));
    for (name, linkage) in [
        ("first", Linkage::Export("first".into())),
        ("callback", Linkage::C),
        ("module_callback", Linkage::C),
        ("package_callback", Linkage::C),
        ("ordinary_public", Linkage::Internal),
    ] {
        assert_eq!(
            p.functions
                .iter()
                .find(|f| f.name == format!("example::{name}"))
                .unwrap()
                .linkage,
            linkage
        );
    }
    assert_eq!(
        p.structs
            .iter()
            .find(|d| d.name == "example::Pair")
            .unwrap()
            .linkage,
        Linkage::Export("Pair".into())
    );
    assert!(
        p.structs
            .iter()
            .filter(|d| d.name == "example::Ordinary")
            .all(|d| d.linkage == Linkage::Internal)
    );
    assert_eq!(p.type_exports.len(), 2);
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend != "c" {
            build.native_library(p, backend == "llvm");
        } else {
            build.library(p);
        }
        build.caller("#include \"library.h\"\nint main(void) { PairAlias p = { .value = 42, .flag = true }; Count n = first(p); nothing(); return n == 42 && guarded(42, 0) == 0 && guarded(42, 2) == 21 && with_fact(9) == 9 ? 0 : 1; }\n");
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        assert!(
            !header.contains("callback")
                && !header.contains("Ordinary")
                && !header.contains("ordinary_public")
                && !header.contains("divide")
        );
    }
}

#[test]
fn publication_is_validated_by_the_backend_not_the_core_checker() {
    use proverb_erase::ir;
    // Mutate a successfully checked and erased library at the boundary
    // actually consumed by all four publication paths.
    let base = compile(
        &format!(
            "{PAIR} {ALIASES}
        pub extern fn left() -> u32 {{ 0 }}
        pub extern fn right() -> u32 {{ 0 }}"
        ),
        1,
    );
    let pair = base
        .structs
        .iter()
        .position(|d| d.name == "example::ProverbPair")
        .unwrap();
    let field = base.structs[pair].fields[0].ty;
    let reject = |edit: fn(&mut ir::Struct)| {
        let mut p = base.clone();
        edit(&mut p.structs[pair]);
        assert_backend_rejects_publication(&p);
    };
    reject(|d| d.linkage = Linkage::Internal); // alias cannot make its target extern
    reject(|d| d.has_erased_fields = true);
    reject(|d| {
        d.fields.clear();
        d.has_erased_fields = true;
    });
    reject(|d| d.copy = false);
    reject(|d| d.discard = false);
    let mut p = base.clone();
    p.enums.push(ir::Enum {
        name: "Choice".into(),
        linkage: Linkage::C,
        variants: vec![],
        untagged: false,
        tag: None,
        tag_values: vec![],
    });
    assert_backend_rejects_publication(&p);
    let mut p = base.clone();
    p.type_exports.push(("Proof".into(), None));
    assert_backend_rejects_publication(&p);
    let mut p = base.clone();
    p.type_exports.push(("ProverbPair".into(), Some(field)));
    assert_backend_rejects_publication(&p);
    for name in ["left", ""] {
        let mut p = base.clone();
        p.functions
            .iter_mut()
            .find(|f| f.name == "example::right")
            .unwrap()
            .linkage = Linkage::Export(name.into());
        assert_backend_rejects_publication(&p);
    }
    let mut nested = compile(NESTED, 1);
    nested
        .structs
        .iter_mut()
        .find(|d| d.name == "example::Inner")
        .unwrap()
        .linkage = Linkage::Internal;
    assert_backend_rejects_publication(&nested);
}

fn assert_backend_rejects_publication(ir: &Program) {
    assert!(
        proverb_backend_llvm::emit(ir, &test_options(), &Default::default()).is_err(),
        "publication reached LLVM generation"
    );
    assert!(
        proverb_backend_c::emit(ir, &test_options()).is_err(),
        "publication reached C generation"
    );
    assert!(
        proverb_backend_c::header(ir).is_err(),
        "publication reached a C header"
    );
    assert!(
        proverb_backend_cranelift::emit(ir, &test_options(), &Default::default()).is_err(),
        "publication reached native generation"
    );
}

#[test]
fn unpublished_source_names_fail_in_separate_c_callers() {
    // Preserve the decided fixture, spelling its visibility in a script.
    let source = include_str!("../../../../../litmus/conservative-extern/publication.accept.prvb")
        .replace("pub(mod)", "pub(self)")
        .replace("pub(pkg)", "pub(crate)");
    let build = Build::new();
    build.library(&compile(&source, 1));
    build.caller("#include \"library.h\"\nint main(void) { Public x = { .value = 42 }; return published(x.value) == 42 ? 0 : 1; }\n");
    let bad_type = include_str!("../../../../../litmus/conservative-extern/private-type.reject.c");
    for name in ["Private", "ModuleType", "PackageType", "Ordinary"] {
        build.write("bad-type.c", &bad_type.replace("Private", name));
        let out = build.command(
            &std::env::var("CC").unwrap_or("cc".into()),
            &[
                "-std=c11",
                "-Werror",
                "-c",
                "bad-type.c",
                "-o",
                "bad-type.o",
            ],
            "unpublished-type",
            false,
        );
        assert!(String::from_utf8_lossy(&out.stderr).contains(name));
    }
    let bad_function =
        include_str!("../../../../../litmus/conservative-extern/private-function.reject.c");
    for name in [
        "private_function",
        "module_function",
        "package_function",
        "ordinary_function",
    ] {
        build.write(
            "bad-function.c",
            &bad_function.replace("private_function", name),
        );
        build.cc(
            &[
                "-std=c11",
                "-Werror",
                "-c",
                "bad-function.c",
                "-o",
                "bad-function.o",
            ],
            "unpublished-prototype",
            true,
        );
        let out = build.command(
            &std::env::var("CC").unwrap_or("cc".into()),
            &["bad-function.o", "library.o", "-o", "bad-function"],
            "unpublished-function",
            false,
        );
        assert!(String::from_utf8_lossy(&out.stderr).contains(name));
    }
}

#[test]
fn public_headers_and_trusted_bindings_keep_wide_layouts_private() {
    let mut ir = compile(
        r#"
fn wide() -> u128 { 18446744073709551616u128 }
pub extern fn answer() -> u32 { if wide() == 18446744073709551616u128 { 42 } else { 0 } }
"#,
        1,
    );
    let header = proverb_backend_c::header(&ir).unwrap();
    assert!(header.contains("uint32_t answer(void)"));
    for private in ["pv_i128", "pv_u128", "PROVERB_FORCE_PORTABLE_INT128"] {
        assert!(!header.contains(private), "{header}");
    }
    let c = proverb_backend_c::emit(&ir, &proverb_backend_c::Options::model_memory()).unwrap();
    let c = format!(
        r#"
#undef __SIZEOF_INT128__
{c}
#ifdef PV_HAS_NATIVE_INT128
#error "private selection macro escaped"
#endif
int main(void) {{ puts(answer() == 42 ? "correct" : "incorrect"); return 0; }}
"#
    );
    assert_eq!(proverb_testkit::run_c(&c, true, true).unwrap(), "correct");
    let wide = ir
        .functions
        .iter_mut()
        .find(|f| f.name == "example::wide")
        .unwrap();
    wide.body = None;
    wide.statements.clear();
    let mut options = proverb_backend_c::Options::model_memory();
    options.bindings.insert(
        "example::wide".into(),
        proverb_backend_c::Binding::External("host_wide".into()),
    );
    let err = proverb_backend_c::emit(&ir, &options).unwrap_err();
    assert!(
        err.contains("private 128-bit integer representation"),
        "{err}"
    );
}

/// An asm block (`asm.exact`) in the backends with an assembler: inputs, a
/// register that goes in and out, one that is only stored, one that the
/// block uses up, and one that it leaves alone. The sum of two numbers and
/// its carry come out only if each is in its place at the right time.
#[test]
#[cfg(target_arch = "x86_64")] // it runs x86-64 instructions
fn an_asm_block_runs_with_its_registers_in_place() {
    use proverb_erase::{Asm, AsmRegister, Place, Stmt};
    let source = "
        fn asm_sum(a: u64, b: u64) -> u64 { a }
        fn asm_carry(a: u64, b: u64) -> u64 { b }
        pub extern fn proverb_answer() -> u32 {
            let big: u64 = 18446744073709551360;
            if asm_sum(big, 255) != 18446744073709551615 { 1 }
            else if asm_carry(big, 255) != 0 { 2 }
            else if asm_sum(big, 300) != 44 { 3 }
            else if asm_carry(big, 300) != 1 { 4 }
            else { 0 }
        }
    ";
    let mut ir = compile(source, 1);
    for f in ir.functions.iter_mut().filter(|f| f.name.contains("asm_")) {
        let [a, b] = [0, 1].map(|i| Place::local(f.params[i].local));
        let register = |name: &str, input, output, changed| AsmRegister {
            name: name.into(),
            input,
            output,
            changed,
        };
        let sum = f.name.ends_with("sum");
        let asm = Asm {
            arch: "x86_64".into(),
            lines: ["mov r10, rcx", "mov rdx, 0", "add rax, r10", "adc rdx, 0"]
                .map(String::from)
                .to_vec(),
            registers: vec![
                register("rax", Some(a.clone()), sum.then(|| a.clone()), true),
                register("rcx", Some(b.clone()), None, false),
                register("rdx", None, (!sum).then_some(b), true),
                register("r10", None, None, true),
            ],
            memory: vec![],
        };
        let n = f.statements.len();
        let body = f.body.expect("a body");
        f.statements.push(Stmt::Asm(asm));
        f.statements
            .push(Stmt::Block(vec![proverb_erase::StmtId(n), body]));
        f.body = Some(proverb_erase::StmtId(n + 1));
    }
    let caller = "
        #include \"library.h\"
        int main(void) {
            return (int)proverb_answer();
        }
    ";
    for llvm in [false, true] {
        let build = Build::new();
        match llvm {
            true => build.native_library(&ir, true),
            false => build.library(&ir),
        }
        build.caller(caller);
    }
}
