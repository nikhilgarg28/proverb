//! What the three backends promise about any runtime IR, checked on IR that
//! Chapter 13 erased from source: the output does not depend on the thread
//! count, malformed IR is refused before it is indexed, and zero-sized
//! fields take no storage.
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_erase::{Linkage, Program, StmtId};
use proverb_target::Target;
use proverb_testkit::{checked, run_c, test_options};

const SOURCE: &str = "
struct Pair { a: u32, b: u32 }

fn sum(p: Pair) -> u32 {
    (p.a % 1000) + (p.b % 1000)
}

pub fn main() -> u32 {
    let mut total: u32 = 0;
    let mut i: u32 = 0;
    while i < 10 {
        total = sum(Pair { a: total, b: i });
        i = i + 1;
    }
    total
}
";

fn erase(source: &str) -> Program {
    erase_for(source, Target::host())
}

fn erase_for(source: &str, target: Target) -> Program {
    checked::with_program(source, target, |checked, _| {
        Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect(1)
            .unwrap()
    })
    .unwrap()
}

/// Two types with one runtime type whose values end differently: each has
/// its own drop glue, which runs its own implementation.
#[test]
fn a_type_with_no_runtime_value_chooses_what_a_drop_runs() {
    let ir = erase(
        "#[derive(Phantom)] struct North { seal: () }
#[derive(Phantom)] struct South { seal: () }
trait Say { fn say() -> u32; }
impl Say for North { fn say() -> u32 { 1 } }
impl Say for South { fn say() -> u32 { 2 } }
struct Held<T: Say> { t: T, n: u32 }
impl<T: Say> Drop for Held<T> { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = T::say(); } }
fn north(h: Held<North>) {}
fn south(h: Held<South>) {}
",
    );
    let glue = |f: &&proverb_erase::Function| f.name.starts_with("$drop<");
    let names: Vec<_> = ir.functions.iter().filter(glue).map(|f| &f.name).collect();
    assert!(matches!(names[..], [a, b] if a != b), "{names:?}");
}

/// The IR with its first function body pointing at no statement.
fn malformed(mut ir: Program) -> (Program, String) {
    let function = ir.functions.iter_mut().find(|f| f.body.is_some()).unwrap();
    function.body = Some(StmtId(usize::MAX));
    let expected = format!(
        "invalid runtime IR: {}: unknown body statement",
        function.name
    );
    (ir, expected)
}

#[test]
fn c_output_is_deterministic_and_malformed_ir_is_rejected() {
    let ir = erase(SOURCE);
    let mut options = test_options();
    options.threads = 1;
    let one = proverb_backend_c::emit(&ir, &options).unwrap();
    options.threads = 8;
    assert_eq!(one, proverb_backend_c::emit(&ir, &options).unwrap());
    let (ir, expected) = malformed(ir);
    assert_eq!(
        proverb_backend_c::emit(&ir, &options).unwrap_err(),
        expected
    );
    assert_eq!(proverb_backend_c::header(&ir).unwrap_err(), expected);
}

/// The length in C is as wide as the target's `usize`.
#[test]
fn c_slices_store_a_usize_length() {
    use proverb_target::{Endian, PointerWidth};
    let source = "fn size(xs: &[u32]) -> usize { xs.len() }
pub fn main() -> u32 { let xs = [1u32, 2, 3]; if size(&xs[1..]) == 2 { 42 } else { 7 } }";
    for (width, bits) in [(PointerWidth::W32, 32), (PointerWidth::W64, 64)] {
        let target = Target::new(width, Endian::Little);
        let ir = erase_for(source, target);
        let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
        let lengths: Vec<&str> = c.lines().filter(|l| l.contains("*data; ")).collect();
        assert!(!lengths.is_empty(), "{c}");
        for line in lengths {
            assert!(
                line.contains(&format!("*data; uint{bits}_t len; }}")),
                "{line}"
            );
        }
    }
}

#[test]
fn llvm_output_is_deterministic_and_malformed_ir_is_rejected() {
    let ir = erase(SOURCE);
    let mut options = test_options();
    options.threads = 1;
    let native = proverb_backend_llvm::NativeOptions {
        optimize: true,
        retain_ir: true,
        ..Default::default()
    };
    let one = proverb_backend_llvm::emit(&ir, &options, &native).unwrap();
    options.threads = 8;
    let many = proverb_backend_llvm::emit(&ir, &options, &native).unwrap();
    assert_eq!(one.object, many.object);
    assert_eq!(one.ir, many.ir);
    assert!(one.ir.unwrap().contains("target triple"));
    let (ir, _) = malformed(ir);
    let error = proverb_backend_llvm::emit(&ir, &options, &native)
        .err()
        .unwrap();
    assert!(error.starts_with("invalid runtime IR:"), "{error}");
}

/// [`llvm_text`] of `kernel` alone.
fn llvm_kernel(source: &str, optimize: bool) -> String {
    llvm_text(source, &["kernel"], optimize)
}

/// LLVM's text for the named functions of `source` and what they call, in a
/// build of the given kind. `kernel` must be one of them, and is kept as an
/// export, whose arguments LLVM knows nothing about. A development build
/// keeps every function it is given, so the standard library's would
/// otherwise be in the text too.
fn llvm_text(source: &str, roots: &[&str], optimize: bool) -> String {
    let target = Target::host();
    let mut ir = checked::with_program(source, target, |checked, main| {
        let module = main.strip_suffix("main").unwrap();
        let roots: Vec<String> = roots.iter().map(|f| format!("{module}{f}")).collect();
        let roots = checked.roots(roots.iter().map(String::as_str)).unwrap();
        Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap()
    })
    .unwrap();
    let kernel = ir.functions.iter_mut().find(|f| f.name.ends_with("kernel"));
    kernel.unwrap().linkage = Linkage::Export("kernel".into());
    let native = proverb_backend_llvm::NativeOptions {
        optimize,
        retain_ir: true,
        ..Default::default()
    };
    let out = proverb_backend_llvm::emit(&ir, &test_options(), &native).unwrap();
    out.ir.unwrap()
}

/// The two recursive calls of `step` move a 520-byte value without a
/// whole-value copy at either call boundary: each argument is lent at the
/// place the caller already holds it, the first result goes straight to
/// `d`, and the second straight to the result address. The only whole-value
/// copies left in that branch are the two the core inserts between two
/// locals of one function (`let $t7 = move(b)`, `let $t10 = move(d)`),
/// which are out of scope. Before lending and direct results, the branch
/// also copied each argument into a call temporary and each result out
/// of one.
#[test]
fn llvm_step_moves_its_large_values_without_call_boundary_copies() {
    let source = "
pub struct Big { pub a: [u64; 64], pub n: u64 }
fn step(b: Big, k: u64) -> Big {
    if k < 2 { let mut c = b; c.n = c.n.wrapping_add(k); return c; }
    let d = step(b, k - 1);
    step(d, k - 2)
}
pub fn main() -> u32 {
    let b = Big { a: [0; 64], n: 0 };
    let r = step(b, 2);
    if r.n == 1 { 42 } else { 0 }
}
";
    let target = Target::host();
    let ir = checked::with_program(source, target, |checked, main| {
        let module = main.strip_suffix("main").unwrap();
        let root = format!("{module}step");
        let roots = checked.roots([root.as_str()]).unwrap();
        Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap()
    })
    .unwrap();
    let native = proverb_backend_llvm::NativeOptions {
        optimize: false,
        retain_ir: true,
        ..Default::default()
    };
    let text = proverb_backend_llvm::emit(&ir, &test_options(), &native)
        .unwrap()
        .ir
        .unwrap();
    let define = text
        .lines()
        .find(|l| {
            l.starts_with("define internal swiftcc void @")
                && l.contains("(ptr %a0, ptr %a1, i64 %a2)")
        })
        .unwrap_or_else(|| panic!("{text}"));
    let name = define
        .split_whitespace()
        .find(|w| w.starts_with("@pv_f"))
        .unwrap()
        .split('(')
        .next()
        .unwrap()
        .to_string();
    let body: Vec<&str> = text[text.find(define).unwrap() + define.len()..]
        .lines()
        .take_while(|l| !l.starts_with('}'))
        .collect();
    // The whole function keeps exactly four whole-value copies: two in
    // the base case (making `c` out of `b`, then returning it; `step` has
    // two different returns, so no local lives at the result address) and
    // the two in the two-call branch.
    assert_eq!(
        body.iter().filter(|l| whole_value_copy(l)).count(),
        4,
        "{text}"
    );
    // The block with both recursive calls.
    let mut blocks: Vec<Vec<&str>> = Vec::new();
    for line in &body {
        // Labels are unindented and end in a colon before any comment.
        if !line.starts_with(' ')
            && line
                .split([' ', ';'])
                .next()
                .is_some_and(|w| w.ends_with(':'))
        {
            blocks.push(vec![]);
        }
        if let Some(last) = blocks.last_mut() {
            last.push(line);
        }
    }
    let block = blocks
        .into_iter()
        .find(|b| b.iter().filter(|l| l.contains(&name)).count() == 2)
        .unwrap_or_else(|| panic!("{text}"));
    let copies: Vec<(&str, &str)> = block
        .iter()
        .filter(|l| whole_value_copy(l))
        .map(|l| pointer_pair(l))
        .collect();
    assert_eq!(
        copies.len(),
        2,
        "the two-call branch keeps only the core's two local-to-local copies: {block:?}"
    );
    let calls: Vec<(&str, &str)> = block
        .iter()
        .filter(|l| l.contains(&name))
        .map(|l| pointer_pair(l))
        .collect();
    assert_eq!(calls.len(), 2, "{block:?}");
    // Each argument is the destination of a copy already in the block: it
    // is lent at the caller's place, not copied into a call temporary.
    for (_, arg) in &calls {
        assert!(
            copies.iter().any(|(dest, _)| dest == arg),
            "argument {arg} was not lent from a place in the block: {block:?}"
        );
    }
    // The first result goes straight to `d`, the source of the second
    // copy, and the second straight to the result address.
    assert_eq!(copies[1].1, calls[0].0, "{block:?}");
    assert_eq!(calls[1].0, "%a0", "{block:?}");
}

/// A 520-byte `memcpy`/`memmove`: the whole `Big` value.
fn whole_value_copy(line: &str) -> bool {
    (line.contains("@llvm.memcpy") || line.contains("@llvm.memmove")) && line.contains("i64 520")
}

/// The two pointer arguments of a call or a copy, in order: the result
/// and the argument for a call, the destination and the source for a copy.
fn pointer_pair(line: &str) -> (&str, &str) {
    let args: Vec<&str> = line
        .split(['(', ')', ',', ' '])
        .filter(|word| word.starts_with('%'))
        .collect();
    let [first, second, ..] = args[..] else {
        panic!("{line}")
    };
    (first, second)
}

/// The backend tells LLVM that a borrowed place is exclusive for the call.
/// Core is what makes it so: no other argument may overlap the place. A copy of
/// that place is no overlap, because the callee gets a pointer to the copy.
#[test]
fn llvm_borrows_are_exclusive_as_core_checks() {
    let source = |call: &str| {
        format!(
            "#[derive(Copy)]
struct Ten {{ a: u32, b: u32, c: u32, d: u32, e: u32, rest: [u32; 5] }}
fn set(old: Ten, from: &Ten, to: &mut Ten) -> u32 {{ to.a = old.b; from.a }}
pub fn kernel(n: u32) -> u32 {{
    let p = Ten {{ a: n, b: 1, c: 2, d: 3, e: 4, rest: [5; 5] }};
    let mut q = p;
    {call}
}}
pub fn main() -> u32 {{ kernel(7) }}"
        )
    };
    let text = llvm_kernel(&source("set(p, &p, &mut q)"), false);
    let set = text
        .lines()
        .find(|l| l.starts_with("define internal swiftcc i32") && l.contains("readonly"))
        .unwrap_or_else(|| panic!("{text}"));
    let params: Vec<&str> = set.split("ptr").skip(1).collect();
    assert_eq!(params.len(), 3, "{set}");
    assert!(!params[0].contains("noalias"), "{set}");
    assert!(
        params[1].contains("noalias readonly dereferenceable(40)"),
        "{set}"
    );
    assert!(
        params[2].contains("noalias writable dereferenceable(40)"),
        "{set}"
    );

    let text = llvm_kernel(&source("set(q, &p, &mut q)"), false);
    let call = text
        .lines()
        .find(|l| {
            l.contains(" = call swiftcc i32 @") && l.contains("(ptr %") && l.contains("readonly")
        })
        .unwrap_or_else(|| panic!("{text}"));
    let passed: Vec<&str> = call
        .split(['(', ')', ',', ' '])
        .filter(|word| word.starts_with('%'))
        .skip(1)
        .collect();
    let [old, from, to] = passed[..] else {
        panic!("{call}")
    };
    assert!(old != to && from != to, "{call}");

    let rejected = checked::with_program(&source("set(p, &q, &mut q)"), Target::host(), |_, _| ());
    let error = format!("{:?}", rejected.unwrap_err());
    assert!(error.contains("two places overlap"), "{error}");
}

/// What lies in a cell may change behind `&` (`cell.holds`), so LLVM is told
/// nothing about a `&` to a type with a cell.
#[test]
fn llvm_may_not_assume_that_a_cell_stays_the_same() {
    let source = "use std::cell::{CellId, PrimitiveCell, Right};
struct Counted { hits: PrimitiveCell<u32>, rest: [u32; 9] }
fn step<i: CellId>(c: &Counted, plain: &[u32; 9], right: &mut Right<i, u32>) -> u32
    needs(@(snap!(c).hits.id() === i))
{
    let was = c.hits.get(&right).wrapping_add(plain[0]);
    c.hits.get_mut(&mut right) = was;
    c.rest[0].wrapping_add(was)
}
pub fn kernel(n: u32) -> u32 {
    let (_, hits, mut right) = PrimitiveCell::new(n);
    let c = Counted { hits, rest: [5; 9] };
    let plain = [1u32; 9];
    let first = step(&c, &plain, &mut right);
    first.wrapping_add(step(&c, &plain, &mut right))
}
pub fn main() -> u32 { kernel(7) }";
    let text = llvm_kernel(source, false);
    let step = text
        .lines()
        .find(|l| l.starts_with("define internal swiftcc i32") && l.contains("readonly"))
        .unwrap_or_else(|| panic!("{text}"));
    let params: Vec<&str> = step.split("ptr").skip(1).collect();
    assert_eq!(params.len(), 2, "{step}");
    for told in ["noalias", "readonly", "dereferenceable"] {
        assert!(!params[0].contains(told), "{step}");
        assert!(params[1].contains(told), "{step}");
    }
}

/// Both sides of a `Merged` may be one place (`perm.merged`), so LLVM is told
/// nothing about where they lie. The other places are still exclusive.
#[test]
fn llvm_may_not_assume_that_the_sides_of_a_merged_differ() {
    let source = "use std::perm::Merged;
struct Ten { a: u32, rest: [u32; 9] }
fn set(m: &mut Merged<Ten, (Ten, u32)>, to: &mut Ten) -> u32 {
    m.left.a = to.a;
    m.right.0.a
}
pub fn kernel(n: u32) -> u32 {
    let mut p = Ten { a: n, rest: [5; 9] };
    let mut q = Ten { a: 1, rest: [6; 9] };
    let mut k = 3u32;
    set(Merged(&mut p, (&mut p, &mut k)), &mut q)
}
pub fn main() -> u32 { kernel(7) }";
    let text = llvm_kernel(source, false);
    let set = text
        .lines()
        .find(|l| l.starts_with("define internal swiftcc i32") && l.contains("writable"))
        .unwrap_or_else(|| panic!("{text}"));
    let params: Vec<&str> = set.split("ptr").skip(1).collect();
    assert_eq!(params.len(), 4, "{set}");
    for side in &params[..3] {
        assert!(!side.contains("noalias"), "{set}");
        assert!(side.contains("writable dereferenceable"), "{set}");
    }
    assert!(params[3].contains("noalias"), "{set}");
}

/// A value of up to four words travels as its words, and a larger one by
/// address, both ways. An array of small numbers uses vector registers.
#[test]
fn llvm_small_values_travel_in_registers() {
    let text = llvm_kernel(
        "#[derive(Copy)]
struct Four { a: u64, b: u64, c: u64, d: u64 }
#[derive(Copy)]
struct Five { a: Four, b: u8 }
struct Held { at: fn(u32) -> u32, tag: [u8; 3] }
enum Part { No, Yes(u32) }
fn turn(x: Four, y: [u8; 11]) -> Four { Four { a: x.b, b: x.c, c: x.d, d: y[10] as u64 } }
fn widen(x: Four, p: Part) -> Five {
    Five { a: x, b: match p { Part::No => 1, Part::Yes(_) => 2 } }
}
fn part(n: u32) -> Part { if n == 0 { Part::No } else { Part::Yes(n) } }
fn held(x: Held) -> Held { Held { at: x.at, tag: [x.tag[2], x.tag[0], x.tag[1]] } }
fn same(n: u32) -> u32 { n }
fn first(x: Five) -> u64 { x.a.a }
fn apply(f: fn(Four, [u8; 11]) -> Four, x: Four) -> Four { f(x, [3; 11]) }
pub fn kernel(n: u32) -> u32 {
    let x = apply(turn, Four { a: n as u64, b: 1, c: 2, d: 3 });
    let h = held(Held { at: same, tag: [1, 2, 3] });
    if first(widen(x, part(n))) == 1 { 7 } else { (h.at)(h.tag[0] as u32) }
}
pub fn main() -> u32 { kernel(7) }",
        false,
    );
    let four = "{ i64, i64, i64, i64 }";
    for signature in [
        format!("{four} @pv_f0(i64 %a0, i64 %a1, i64 %a2, i64 %a3, <11 x i8> %a4)"),
        "void @pv_f0(ptr %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5)".into(),
        "i64 @pv_f0(i32 %a0)".into(),
        "{ ptr, i64 } @pv_f0(ptr %a0, i64 %a1)".into(),
        "i64 @pv_f0(ptr %a0)".into(),
        format!("{four} @pv_f0(ptr %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4)"),
    ] {
        let (result, params) = signature.split_once("@pv_f0").unwrap();
        let start = format!("define internal swiftcc {result}@pv_f");
        let found = text.lines().any(|l| {
            l.strip_prefix(&start).is_some_and(|l| {
                l.trim_start_matches(|c: char| c.is_ascii_digit())
                    .starts_with(params)
            })
        });
        assert!(found, "{signature}\n{text}");
    }
    // The call through a pointer agrees with the function it reaches.
    assert!(text.contains(&format!("call swiftcc {four} %")), "{text}");
}

/// A copy of a small value moves the words that a call would pass, so that a
/// pointer stays whole. A larger value is copied as bytes.
#[test]
fn llvm_copies_a_small_value_by_its_words() {
    let copy = |fields: &str, value: &str| {
        let text = llvm_kernel(
            &format!(
                "#[derive(Copy)]
struct Inner {{ {fields} }}
#[derive(Copy)]
struct Outer {{ inner: Inner }}
fn same(n: u32) -> u32 {{ n }}
fn twice(x: Outer) -> u32 {{ let y = x; let z = y; (z.inner.f)(z.inner.n) }}
pub fn kernel(n: u32) -> u32 {{ twice(Outer {{ inner: Inner {{ {value} }} }}) }}
pub fn main() -> u32 {{ kernel(7) }}"
            ),
            false,
        );
        let twice = text
            .split("define ")
            .find(|f| f.contains("internal swiftcc i32") && f.contains("ptr %a0"))
            .unwrap_or_else(|| panic!("{text}"));
        twice.to_string()
    };
    let small = copy("f: fn(u32) -> u32, n: u32", "f: same, n: n");
    assert!(small.contains("load ptr, ptr"), "{small}");
    assert!(!small.contains("memmove"), "{small}");
    let large = copy(
        "f: fn(u32) -> u32, n: u32, rest: [u64; 3]",
        "f: same, n: n, rest: [0; 3]",
    );
    assert!(large.contains("memmove"), "{large}");
}

/// The payload of `Two` starts inside the first word and ends in the second.
/// Its fields and the words agree on where to cut, so that LLVM can take the
/// value apart once the calls are inlined.
#[test]
fn llvm_keeps_an_inlined_enum_out_of_memory() {
    let text = llvm_kernel(
        "#[derive(Copy)]
struct Pair { x: u32, y: u32 }
enum Shape { Dot, One(Pair), Two(u32, u32) }
fn shape(n: u32) -> Shape {
    if n == 0 { Shape::Dot } else if n == 1 { Shape::Two(n, 3) } else { Shape::One(Pair { x: 4, y: n }) }
}
fn size(s: Shape) -> u32 {
    match s { Shape::Dot => 0, Shape::One(p) => p.x ^ p.y, Shape::Two(a, b) => a ^ b }
}
pub fn kernel(n: u32) -> u32 { size(shape(n)) }
pub fn main() -> u32 { kernel(7) }",
        true,
    );
    assert!(!text.contains("alloca"), "{text}");
}

/// A borrowed slice is passed as the address of its elements, which carries
/// the promise that nothing else reaches them, and its length. The promise
/// lets LLVM swap several elements at once when one part is read backwards.
/// The length ends where the elements would take more than `isize::MAX` bytes.
#[test]
fn llvm_borrowed_slices_are_a_pointer_and_a_length() {
    let text = llvm_kernel(
        "fn swap_ends(a: &mut [u32], b: &mut [u32], from: &[u32], n: usize)
    needs(@(n === a.len()), @(n === b.len()))
{
    let mut i = 0usize;
    let mut left: @(n === a.len()) = _;
    let mut right: @(n === b.len()) = _;
    while i < n {
        let j = n - 1 - i;
        let t = a[i];
        a[i] = b[j];
        left = _;
        b[j] = if j < from.len() { from[j] } else { t };
        right = _;
        i = i + 1;
    }
}
pub fn kernel(n: u32) -> u32 {
    let from = [n; 2];
    let mut xs = [n; 9];
    swap_ends(&mut xs[0..4], &mut xs[4..8], &from[..], 4);
    xs[0]
}
pub fn main() -> u32 { kernel(7) }",
        false,
    );
    let swap = text
        .lines()
        .find(|l| l.starts_with("define internal swiftcc void") && l.contains("i64 %a6"))
        .unwrap_or_else(|| panic!("{text}"));
    let slice = |facts: &str, i: usize| {
        let end = (1u64 << 63) / 4;
        format!("ptr {facts} %a{i}, i64 range(i64 0, {end}) %a{}", i + 1)
    };
    let params = [
        slice("noalias", 0),
        slice("noalias", 2),
        slice("noalias readonly", 4),
        "i64 %a6".into(),
    ];
    assert!(swap.contains(&params.join(", ")), "{swap}");
}

/// A borrowed slice can be read in full, so a search may load elements after
/// the one it stops at. LLVM 19 has no way to say so for a length that is not
/// a constant.
#[test]
fn llvm_knows_a_borrowed_slice_can_be_read_in_full() {
    let text = llvm_kernel(
        "fn find(xs: &[u32], x: u32) -> usize {
    let mut i = 0usize;
    while i < xs.len() {
        if xs[i] == x { return i; }
        i = i + 1;
    }
    xs.len()
}
pub fn kernel(n: u32) -> u32 {
    let xs = [n; 9];
    u32::truncate(find(&xs[..], 7))
}
pub fn main() -> u32 { kernel(7) }",
        false,
    );
    let facts = text.matches("[ \"dereferenceable\"(ptr ").count();
    let known = proverb_backend_llvm::llvm_major().unwrap() >= 23;
    assert_eq!(facts, usize::from(known), "{text}");
    if known {
        let fact = text
            .lines()
            .position(|l| l.contains("[ \"dereferenceable\""));
        let before = text.lines().nth(fact.unwrap() - 1).unwrap();
        assert!(
            before.contains("mul nuw nsw i64") && before.ends_with(", 4"),
            "{before}"
        );
    }
}

/// A function without a loop does not repeat the fact above. Inlined into the
/// loop of a search, that would keep LLVM from comparing several elements at
/// once.
#[test]
fn llvm_vectorizes_a_search_that_reads_through_a_function() {
    let source = "fn first(xs: &[u8]) -> u8 { if xs.len() == 0 { 0 } else { xs[0] } }
fn ascii(xs: &[u8]) -> bool {
    let mut i = 0usize;
    while i < xs.len() {
        if first(&xs[i..]) >= 128 { return false; }
        i = i + 1;
    }
    true
}
fn all(xs: &[u8]) -> bool { ascii(&xs) }
pub fn kernel(n: u32) -> u32 {
    let xs = [u8::truncate(n); 999];
    if all(&xs[..]) { 1 } else { 0 }
}
pub fn main() -> u32 { kernel(7) }";
    let known = proverb_backend_llvm::llvm_major().unwrap() >= 23;
    let facts = |text: &str| text.matches("[ \"dereferenceable\"(ptr ").count();
    // `ascii` and its caller `all` say it. `first` does not: its `if` joins two
    // paths but runs no loop.
    let text = llvm_kernel(source, false);
    assert_eq!(facts(&text), if known { 2 } else { 0 }, "{text}");
    if known {
        let text = llvm_kernel(source, true);
        assert!(text.contains("load <16 x i8>"), "{text}");
    }
}

/// A search that counts as it goes, and stops the program where the count
/// would overflow, compares several elements at once only if LLVM knows that a
/// slice is too short for that. Elements without bytes can be that many.
#[test]
fn llvm_vectorizes_a_search_that_counts_with_a_check() {
    let source = "use std::ops::{abort};
use std::perm::Abort;
fn find(xs: &[u8], x: u8) -> usize needs(Abort) {
    let mut i = 0usize;
    let mut n = 0usize;
    while i < xs.len() {
        if xs[i] == x { return n; }
        i = i + 1;
        if n < 18446744073709551615 { n = n + 1; } else { abort() }
    }
    n
}
fn size(xs: &[()]) -> usize { xs.len() }
pub fn kernel(n: u32) -> u32 needs(Abort) {
    let xs = [u8::truncate(n); 999];
    let none = [(); 3];
    u32::truncate(find(&xs[..], 7).wrapping_add(size(&none[..])))
}
pub fn main() -> u32 needs(Abort) { kernel(7) }";
    let text = llvm_kernel(source, false);
    let ends = |end: &str| {
        text.matches(&format!("i64 range(i64 0, {end}) %a1"))
            .count()
    };
    assert_eq!(ends("-9223372036854775808"), 1, "{text}");
    let size = text
        .lines()
        .find(|l| l.starts_with("define internal ") && l.contains("i64 %a1)"));
    assert!(size.is_some(), "{text}");
    if proverb_backend_llvm::llvm_major().unwrap() >= 23 {
        let text = llvm_kernel(source, true);
        assert!(text.contains("load <16 x i8>"), "{text}");
    }
}

/// A value comes back to a place borrowed by `&mut` whether or not the body
/// writes one. So a loop that writes there for only some elements may keep the
/// value in a register and write it once at the end, and use SIMD.
#[test]
fn llvm_vectorizes_a_loop_that_sometimes_writes_through_a_borrow() {
    let source = "struct Stats { even: u32, last: u32 }
fn count(xs: &[u32], s: &mut Stats) {
    let mut i = 0usize;
    while i < xs.len() {
        if xs[i] & 1 == 0 { s.even = s.even.wrapping_add(1); }
        i = i + 1;
    }
}
pub fn kernel(n: u32) -> u32 {
    let xs = [n; 999];
    let mut s = Stats { even: 0, last: n };
    count(&xs[..], &mut s);
    s.even.wrapping_add(s.last)
}
pub fn main() -> u32 { kernel(7) }";
    let text = llvm_kernel(source, true);
    assert!(text.contains("phi <4 x i32>"), "{text}");
}

/// The numbers in `needs` that bound a parameter reach LLVM. Facts of another
/// form are left out, and limits that say nothing about the type are too.
#[test]
fn llvm_knows_the_numbers_that_needs_puts_on_a_parameter() {
    for (ty, needs, range) in [
        ("u32", "@(n <= 4096)", Some("i32 range(i32 0, 4097)")),
        ("u32", "@(n < 4096)", Some("i32 range(i32 0, 4096)")),
        ("u32", "@(0 < n)", Some("i32 range(i32 1, 0)")),
        ("u32", "@(3 <= n && n < 10)", Some("i32 range(i32 3, 10)")),
        ("u32", "@(n >= 3), @(n <= 9)", Some("i32 range(i32 3, 10)")),
        (
            "u32",
            "@(n < 9), @(n < 5), @(n < 7)",
            Some("i32 range(i32 0, 5)"),
        ),
        // LLVM prints the end as a signed number, 3000000001 - 2^32.
        (
            "u32",
            "@(n <= 3000000000)",
            Some("i32 range(i32 0, -1294967295)"),
        ),
        ("u8", "@(n < 100)", Some("i8 range(i8 0, 100)")),
        ("usize", "@(n <= 4096)", Some("i64 range(i64 0, 4097)")),
        ("u128", "@(n <= 4096)", Some("i128 range(i128 0, 4097)")),
        ("u32", "@(n <= 4294967295)", None),
        ("u8", "@(n <= 4096)", None),
        ("u32", "@(n + 1 <= 4096)", None),
        ("u32", "@(n <= m)", None),
        ("u32", "@(n != 7)", None),
        ("i32", "@(0 <= n && n <= 4096)", None),
    ] {
        // `limited` is never called, so no value has to meet its `needs`.
        let text = llvm_text(
            &format!(
                "pub fn limited(n: {ty}, m: u32, mark: u128) -> {ty} needs({needs}) {{ n }}
pub fn kernel(n: u32) -> u32 {{ n }}
pub fn main() -> u32 {{ kernel(7) }}"
            ),
            &["kernel", "limited"],
            false,
        );
        // `mark` tells it from the functions of std that have a range
        let found: Vec<&str> = text
            .lines()
            .filter(|l| l.starts_with("define") && l.contains("i128 %") && l.contains(" range("))
            .collect();
        match range {
            Some(range) => assert!(
                matches!(found[..], [l] if l.contains(&format!("({range} %"))),
                "{needs}: {found:?}"
            ),
            None => assert!(found.is_empty(), "{needs}: {found:?}"),
        }
    }
}

/// A match arm with a proof that it cannot run costs nothing: neither the
/// arm nor a test for it is left. LLVM cannot see here that `slot <= i`.
#[test]
fn llvm_leaves_no_code_for_an_impossible_arm() {
    let text = llvm_kernel(
        "fn encode(slot: usize) -> (r: Option<u32>)
    gives(@(slot < 256 ==> matches!(r, Some(_))))
{
    if slot < 256 { Some(slot as u32) } else { None }
}
pub fn kernel(n: u32) -> u32 {
    let mut i = 0usize;
    let mut slot = 0usize;
    let mut total = n;
    let mut bound: @(slot <= i) = _;
    while i < 256 {
        total = total.wrapping_mul(encode(slot).unwrap());
        if total < 2147483648 { slot = slot + 1; i = i + 1; bound = _; }
        else { i = i + 1; bound = _; }
    }
    total
}
pub fn main() -> u32 { kernel(7) }",
        true,
    );
    assert!(text.contains("@kernel"), "{text}");
    assert!(!text.contains("abort"), "{text}");
}

/// One function reports every failed check, so a check costs the function that
/// holds it one call and does not stop it from being inlined.
#[test]
fn llvm_reports_every_check_through_one_function() {
    let text = llvm_kernel(
        "use std::ops::{abort};
use std::perm::Abort;
pub fn kernel(n: u32) -> u32 needs(Abort) {
    if n == 1 { abort() }
    if n == 2 { abort() }
    n
}
pub fn main() -> u32 needs(Abort) { kernel(7) }",
        false,
    );
    assert_eq!(text.matches("call i32 @fputs(").count(), 1, "{text}");
    assert!(
        text.matches("call void @pv_abort(ptr").count() >= 2,
        "{text}"
    );
}

/// A match on an enum that only checked code can write trusts its tag in a
/// release build: no range check, no abort. Development still checks it, and
/// an `extern enum`, whose tag C can write, is checked in both.
#[test]
fn llvm_trusts_a_tag_only_checked_code_can_write() {
    let ordinary = |optimize: bool| {
        llvm_kernel(
            "enum Pick { Left(u32), Right(u32) }
pub fn kernel(n: u32) -> u32 {
    let pick = if n == 0 { Pick::Left(n) } else { Pick::Right(n) };
    match pick { Pick::Left(x) => x, Pick::Right(x) => x.wrapping_add(1) }
}
pub fn main() -> u32 { kernel(7) }",
            optimize,
        )
    };
    // Development checks every tag. (The declaration of `@abort` and the
    // `@pv_message6` global are emitted unconditionally, so the call is
    // what counts.)
    let text = ordinary(false);
    assert!(text.contains("call void @abort"), "{text}");
    assert!(text.contains("@pv_message6"), "{text}");
    // Release trusts a tag that checked code alone wrote. LLVM may
    // fold the match away altogether, so nothing is asserted about the
    // `unreachable` arm itself: only that no check remains.
    let text = ordinary(true);
    assert!(!text.contains("call void @abort"), "{text}");
    assert!(!text.contains("@pv_message6"), "{text}");

    let foreign = |optimize: bool| {
        llvm_kernel(
            "#[repr(u8)] #[derive(Copy)]
pub extern enum Kind { Deletion, Value }
pub fn kernel(k: Kind) -> u32 {
    match k { Kind::Deletion => 0, Kind::Value => 1 }
}
pub fn main() -> u32 { kernel(Kind::Value) }",
            optimize,
        )
    };
    for optimize in [false, true] {
        let text = foreign(optimize);
        assert!(
            text.contains("call void @abort"),
            "optimize={optimize}\n{text}"
        );
        assert!(text.contains("@pv_message6"), "optimize={optimize}\n{text}");
    }

    // An `extern enum` inside an ordinary one is still checked when the
    // inner value is matched, in release as in development.
    let nested = |optimize: bool| {
        llvm_kernel(
            "#[repr(u8)] #[derive(Copy)]
pub extern enum Color { Red, Green }
pub fn kernel(c: &Option<Color>) -> u32 {
    match c {
        Some(color) => match color { Color::Red => 1, Color::Green => 2 },
        None => 0,
    }
}
pub fn main() -> u32 { let c = Some(Color::Red); kernel(&c) }",
            optimize,
        )
    };
    for optimize in [false, true] {
        let text = nested(optimize);
        assert!(
            text.contains("call void @abort"),
            "optimize={optimize}\n{text}"
        );
        assert!(text.contains("@pv_message6"), "optimize={optimize}\n{text}");
    }
}

/// A conversion that Core proved exact says so to LLVM; one that drops bits
/// does not.
#[test]
fn llvm_proved_conversions_keep_the_value() {
    let text = llvm_kernel(
        "fn narrow(n: i64) -> u32 {
    if 0 <= n && n < 1000 { (n as u32) ^ u32::truncate(n as u64) } else { 0 }
}
pub fn kernel(n: u32) -> u32 { narrow(n as i64) }
pub fn main() -> u32 { kernel(7) }",
        false,
    );
    assert_eq!(text.matches("trunc nuw i64").count(), 1, "{text}");
    assert!(text.contains("trunc i64"), "{text}");
}

/// A loaded `bool` is 0 or 1, and a loaded `u8` can be any byte.
#[test]
fn llvm_knows_a_loaded_bool_is_0_or_1() {
    for (ty, value, known) in [("bool", "n == 7", true), ("u8", "u8::truncate(n)", false)] {
        let source = format!(
            "fn copy(from: &{ty}, to: &mut {ty}) {{ to = from; }}
pub fn kernel(n: u32) -> u32 {{
    let a = {value};
    let mut b = a;
    copy(&a, &mut b);
    0
}}
pub fn main() -> u32 {{ kernel(7) }}"
        );
        let text = llvm_kernel(&source, false);
        let copy = text
            .split("define internal")
            .find(|f| {
                f.contains(
                    "readonly dereferenceable(1) %a0, ptr noalias writable dereferenceable(1)",
                )
            })
            .unwrap_or_else(|| panic!("{text}"));
        let loads: Vec<&str> = copy.lines().filter(|l| l.contains(" = load i8")).collect();
        assert!(!loads.is_empty(), "{copy}");
        assert!(
            loads.iter().all(|l| l.contains("!range") == known),
            "{copy}"
        );
    }
}

/// The release code for `[x; N]` must not grow with `N`: compile time would
/// grow with it.
#[test]
fn llvm_array_fills_have_the_same_code_size_at_every_length() {
    let native = proverb_backend_llvm::NativeOptions {
        optimize: true,
        retain_ir: true,
        ..Default::default()
    };
    let lines = |fill: &str, count: u32| {
        let mut ir = erase(&format!(
            "pub fn kernel(n: u32) -> u32 {{
    let xs = [{fill}; {count}];
    let mut i = 0usize;
    let mut sum = 0u32;
    while i < {count} {{ sum = sum.wrapping_add(xs[i]); i = i + 1; }}
    sum
}}
pub fn main() -> u32 {{ kernel(7) }}"
        ));
        // LLVM keeps the body of an export, whose argument it does not know.
        let kernel = ir.functions.iter_mut().find(|f| f.name.ends_with("kernel"));
        kernel.unwrap().linkage = Linkage::Export("kernel".into());
        let out = proverb_backend_llvm::emit(&ir, &test_options(), &native).unwrap();
        let text = out.ir.unwrap();
        assert!(text.contains("@kernel"), "{text}");
        text.lines().count()
    };
    for fill in ["0u32", "1u32", "n"] {
        assert_eq!(lines(fill, 1 << 12), lines(fill, 1 << 14), "{fill}");
    }
}

#[test]
fn cranelift_output_is_deterministic_and_malformed_ir_is_rejected() {
    let ir = erase(SOURCE);
    let mut options = test_options();
    options.threads = 1;
    let native = proverb_backend_cranelift::NativeOptions {
        optimize: true,
        retain_ir: true,
    };
    let one = proverb_backend_cranelift::emit(&ir, &options, &native).unwrap();
    options.threads = 8;
    let many = proverb_backend_cranelift::emit(&ir, &options, &native).unwrap();
    assert_eq!(one.object, many.object);
    assert_eq!(one.ir, many.ir);
    assert!(one.ir.unwrap().contains("function"));
    let (ir, _) = malformed(ir);
    let error = proverb_backend_cranelift::emit(&ir, &options, &native)
        .err()
        .unwrap();
    assert!(error.starts_with("invalid runtime IR:"), "{error}");
}

#[test]
fn zero_sized_fields_add_no_native_storage() {
    let ir = erase(
        "
struct Empty {}

struct MixedZero { before: Empty, x: u32, after: () }

pub fn main() -> u32 {
    let m = MixedZero { before: Empty {}, x: 7, after: () };
    m.x
}
",
    );
    let mixed = ir
        .structs
        .iter()
        .position(|s| s.name.ends_with("MixedZero"))
        .unwrap_or_else(|| panic!("no MixedZero in {:?}", ir.structs));
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    let slot = ir
        .types
        .iter()
        .position(|t| *t == proverb_erase::Type::Struct(mixed))
        .unwrap();
    let ty = proverb_backend_c::c_type(&ir, proverb_erase::TypeId(slot));
    let checks = format!(
        "_Static_assert(sizeof({ty}) == sizeof(uint32_t), \"zero-sized fields took storage\");\n_Static_assert(_Alignof({ty}) == _Alignof(uint32_t), \"zero-sized fields changed alignment\");\nint main(void) {{ return 0; }}\n"
    );
    let c = c + &proverb_backend_c::namespace_types(&ir, &checks);
    assert_eq!(run_c(&c, false, true).unwrap(), "");
}
