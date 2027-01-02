//! Constants and statics whose values have parts (`const.expr`), and the
//! storage of a `static mut` (`static.mut.handle`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const TYPES: &str = "#[derive(Copy, Literal)]
struct Limits { low: u32, high: u32 }
#[derive(Copy, Literal)]
enum Shape { Dot, Square(u32), Seen(Limits) }
#[derive(Literal)]
struct Pair<A, B> { a: A, b: B }
";

#[test]
fn a_constant_may_be_a_struct_an_enum_an_array_or_a_tuple() {
    runs(&format!(
        "{TYPES}
const RANGE: Limits = Limits {{ low: 4, high: 10 }};
const SHAPES: [Shape; 3] = [Shape::Dot, Shape::Square(7), Shape::Seen(RANGE)];
const BOTH: Pair<Limits, (bool, [u8; 4])> = Pair {{ a: RANGE, b: (true, [3; 4]) }};
fn size(s: Shape) -> u32 {{
    match s {{ Shape::Dot => 1, Shape::Square(n) => n, Shape::Seen(l) => l.high }}
}}
fn main() -> u32 {{
    let [s0, s1, s2] = SHAPES;
    let both = BOTH;
    let on: u32 = if both.b.0 {{ 20 }} else {{ 0 }};
    size(s0).wrapping_add(size(s1)).wrapping_add(size(s2))
        .wrapping_add(both.a.low).wrapping_add(on)
}}"
    ));
}

/// The fields of a constant are private to its module, and its users still
/// get its value.
#[test]
fn a_constant_with_private_fields_is_used_from_outside() {
    runs(
        "mod limits {
    #[derive(Literal)]
    pub struct Limits { low: u32, high: u32 }
    impl Limits { pub fn sum(&self) -> u32 { self.low.wrapping_add(self.high) } }
    pub const RANGE: Limits = Limits { low: 2, high: 40 };
}
use limits::RANGE;
fn main() -> u32 {
    let range = RANGE;
    range.sum()
}",
    );
}

#[test]
fn a_proof_knows_a_constants_fields() {
    runs(&format!(
        "{TYPES}
const RANGE: Limits = Limits {{ low: 4, high: 42 }};
fn above(n: u32, high: u32) -> u32 needs(@(n < high)) {{ high }}
fn main() -> u32 {{
    let high = RANGE.high;
    above(RANGE.low, high)
}}"
    ));
}

#[test]
fn a_static_mut_starts_with_its_initializer_and_keeps_what_is_written() {
    runs(
        "static mut PAIR: (Option<u32>, (u32, bool)) = (Some(4), (20, true));
fn main() -> u32 needs(Globals) {
    let Some(mut first) = PAIR.acquire() else { return 1; };
    let n = (first.get().1).0;
    first.get_mut() = (None, (n.wrapping_add(22), false));
    PAIR.release(first);
    let Some(again) = PAIR.acquire() else { return 3; };
    let m = (again.get().1).0;
    PAIR.release(again);
    m
}",
    );
}

#[test]
fn the_type_of_a_constant_can_be_written_out() {
    refused(
        "struct Limits { low: u32 }
const RANGE: Limits = Limits { low: 1 };
fn main() {}",
        "P0262",
        "write `#[derive(Literal)]` on the declaration of `Limits`",
    );
    refused(
        "#[derive(Literal)]
struct Cursor { at: Ptr<u8>, line: u32 }
fn main() {}",
        "P0260",
        "its field `at` is `Ptr<u8>`, which is not",
    );
}

#[test]
fn an_initializer_cannot_call_a_runtime_function() {
    let program = |initializer: &str| {
        format!(
            "fn five() -> u32 {{ 5 }}
static LIMIT: u32 = 5;
const HANDLE: Static<u32> = LIMIT;
const TEXT: Static<str> = \"five\";
const SIZES: [u32; 2] = [5, 6];
static mut COUNT: u32 = {initializer};
fn main() {{}}"
        )
    };
    for (initializer, does) in [
        ("five()", "call a function"),
        ("SIZES[five() as usize]", "call a function"),
        ("HANDLE.get()", "call a method"),
        ("match true { true => 1, false => 2 }", "use `match`"),
        ("{ let n = 1; n }", "have statements"),
        ("LIMIT", "read the static `LIMIT`"),
        ("HANDLE.*", "read what a `Static` leads to"),
    ] {
        let message = format!("a constant cannot {does}");
        refused(&program(initializer), "P0330", &message);
    }
}

/// `const.expr`: a constant is read in parts, and chosen by `if`. Each value
/// is compared with what the same code gives when it runs.
#[test]
fn a_constant_is_made_from_parts_of_others() {
    runs(&format!(
        "{TYPES}
#[derive(Literal)]
struct Route {{ name: Static<str>, stops: [u32; 3], limits: Limits }}
const ROUTE: Route = Route {{ name: \"north\", stops: [4, 8, 15], limits: Limits {{ low: 2, high: 9 }} }};
const SMALL: bool = ROUTE.limits.high < 10;
const STOP: u32 = ROUTE.stops[1] + ROUTE.limits.low;
const LAST: u32 = ROUTE.stops[ROUTE.stops.len() - 1];
const CHOSEN: u32 = if SMALL {{ STOP }} else if STOP > 100 {{ 100 }} else {{ LAST }};
const SHAPE: Shape = if SMALL {{ Shape::Square(CHOSEN) }} else {{ Shape::Dot }};
const GRID: [[u32; 4]; 2] = [[1; 4], [2, 3, 4, 5]];
const CELL: u32 = GRID[1][2] + GRID[0][3];
const LETTERS: usize = ROUTE.name.len();
static NAMES: [Static<str>; 2] = [\"ab\", ROUTE.name];

fn count(xs: &[u32; ROUTE.name.len()]) -> usize {{ xs.len() }}
fn table() -> [u32; GRID[1].len()] {{ [CELL; 4] }}

fn main() -> u32 {{
    let square = match SHAPE {{ Shape::Square(n) => n, Shape::Dot => 0, Shape::Seen(_) => 0 }};
    let parts = CHOSEN == 10 && LAST == 15 && square == 10 && CELL == 5;
    let letters = [0; LETTERS];
    let lengths = LETTERS == 5 && count(&letters) == 5 && NAMES[1].*.len() == 5;
    let table = table();
    if parts && lengths && table[3] == 5 {{ 42 }} else {{ 1 }}
}}"
    ));
}

/// `const.eval`: only the branch taken is worked out, and both are checked.
/// `const.eval.supplied`: a size and an alignment in a constant are those
/// that the program finds when it runs.
#[test]
fn a_constant_knows_the_size_and_alignment_of_a_type() {
    let types = [
        "bool",
        "char",
        "u8",
        "i16",
        "u32",
        "i64",
        "u128",
        "usize",
        "f32",
        "f64",
        "Ptr<u64>",
        "fn(u32) -> u32",
        "Static<u32>",
        "Static<str>",
        "Static<[u16]>",
        "()",
        "(u8, u64, u8)",
        "[(u8, u16); 3]",
        "[[u64; 0]; 7]",
        "Option<Ptr<u8>>",
        "Option<u64>",
        "Option<()>",
        "Option<Static<str>>",
        "Option<Static<u32>>",
        "Option<Option<Ptr<u8>>>",
        "Result<u8, u128>",
        "Empty",
        "Dots",
        "One",
        "Three",
        "Bits",
        "Line",
        "Wide<16>",
        "Wide<LANES>",
        "Checked",
        "Mark",
        "Marked",
        "Tagged<u16>",
        "Keyed<u8>",
        "Keyed<u8, u64>",
        "Short",
        "Rows<u8, 3>",
        "Node",
        "extern fn(u32) -> u32",
        "Option<extern fn(u32) -> u32>",
        "Kind",
        "Item",
        "Option<Item>",
    ];
    let each = |name: &str| -> String {
        let calls = types.map(|ty| format!("{name}<{ty}>()"));
        calls.join(", ")
    };
    let tests: String = (types.iter().enumerate())
        .map(|(i, ty)| {
            format!(
                "if sizes[{i}] != size_of<{ty}>() || aligns[{i}] != align_of<{ty}>() {{ return {}; }}\n",
                i + 100
            )
        })
        .collect();
    let n = types.len();
    runs(&format!(
        "{TYPES}
struct Empty {{}}
enum Dots {{ A, B, C }}
enum One {{ Only(u8) }}
enum Three {{ A(u8), B((u64, u8)), C }}
union Bits {{ Word(u32), Bytes([u8; 6]) }}
#[repr(align(64))]
struct Line {{ at: u32 }}
#[repr(align(N))]
struct Wide<const N: usize> {{ lanes: [u8; N], count: u16 }}
const LANES: usize = 32;
struct Checked {{ n: u32, small: @(n < 10), more: u8 }}
#[derive(Phantom)]
struct Mark {{ n: Nat }}
#[derive(Phantom)]
enum Marked {{ With(Mark) }}
struct Tagged<T> {{ mark: Marked, value: T, tail: u8 }}
struct Keyed<K, V = K> {{ key: K, value: V }}
type Short = Pair<u8, (u8, u16)>;
type Row<T, const N: usize> = [T; N];
struct Rows<T, const N: usize> {{ rows: Row<[T; N], 2>, last: u32 }}
struct Node {{ next: Option<Ptr<Node>>, pad: [u8; PAD] }}
#[repr(i16)]
#[derive(Copy)]
extern enum Kind {{ Deletion, Value }}
#[repr(C, u8)]
#[derive(Copy)]
extern enum Item {{ Empty, Full(u64), Half(u16) }}
const PAD: usize = 64 - size_of<Option<Ptr<Node>>>();
const SIZES: [usize; {n}] = [{}];
const ALIGNS: [usize; {n}] = [{}];
struct Framed {{ body: [u8; size_of<Three>() * 2], tail: [u8; align_of<Line>()] }}
fn framed() -> usize {{ size_of<Framed>() }}
const FRAMED: usize = SIZES[29] * 2 + 64;
fn main() -> u32 {{
    let sizes = SIZES;
    let aligns = ALIGNS;
    {tests}
    if framed() == FRAMED {{ 42 }} else {{ 1 }}
}}",
        each("size_of"),
        each("align_of"),
    ));
}

/// A constant may stand for a const parameter in every type, also in the
/// type arguments of a call.
#[test]
fn a_constant_is_an_argument_of_a_type() {
    runs(
        "struct Wide<const N: usize> { lanes: [u8; N], count: u16 }
const LANES: usize = 32;
const SIZE: usize = size_of<Wide<LANES>>();
fn wide(w: Wide<LANES>) -> usize { size_of<Wide<LANES>>().wrapping_sub(SIZE) }
fn main() -> u32 {
    let w: Wide<LANES> = Wide { lanes: [0; LANES], count: 42 };
    let n = w.count as u32;
    if wide(w) == 0 { n } else { 1 }
}",
    );
}

#[test]
fn a_branch_that_is_not_taken_is_checked_and_not_computed() {
    runs(
        "const PAGE: u32 = 4096;
const SHARE: u32 = if PAGE == 0 { 100 / PAGE } else { 42 };
fn main() -> u32 { SHARE }",
    );
    refused(
        "const A: u32 = if true { 1 } else { false }; fn main() {}",
        "P0200",
        "expected `u32`",
    );
    refused(
        "fn f() -> u32 { 1 } const A: u32 = if true { 1 } else { f() }; fn main() {}",
        "P0330",
        "a constant cannot call a function",
    );
}

/// Each part that a constant or an array length reads must be there.
#[test]
fn a_part_of_a_constant_must_exist() {
    let program = |rest: &str| {
        format!(
            "mod limits {{
    #[derive(Literal)]
    pub struct Limits {{ low: usize, pub high: usize }}
    pub const RANGE: Limits = Limits {{ low: 2, high: 4 }};
}}
use limits::RANGE;
const SIZES: [usize; 2] = [8, 16];
{rest}
fn main() {{}}"
        )
    };
    for (rest, code, message) in [
        (
            "const A: usize = SIZES[2];",
            "P0207",
            "`SIZES[2]` is out of bounds",
        ),
        (
            "const A: usize = SIZES[SIZES[0]];",
            "P0207",
            "the index is 8, and the array has 2 elements",
        ),
        (
            "struct B { b: [u8; SIZES[2]] }",
            "P0207",
            "`SIZES[2]` is out of bounds",
        ),
        (
            "struct B { b: [u8; RANGE.wide] }",
            "P0203",
            "`Limits` has no field `wide`",
        ),
        ("struct B { b: [u8; RANGE.low] }", "P0204", "low"),
        ("const A: usize = RANGE.low;", "P0204", "low"),
        (
            "struct B { b: [u8; SIZES] }",
            "P0200",
            "expected `usize`, found an array",
        ),
        (
            "struct B { b: [u8; SIZES[0] - 9] }",
            "P0207",
            "`8 - 9` overflows `usize`",
        ),
    ] {
        refused(&program(rest), code, message);
    }
}

/// `const.eval.order`: one error for a circle, which shows the whole way.
#[test]
fn a_constant_never_needs_its_own_value() {
    let once = |program: &str, messages: &[&str]| {
        let w = workspace::Workspace::new();
        w.write("main.prvb", format!("{program}\nfn main() {{}}"));
        let out = w.run(&["check", "main.prvb"]);
        let found = String::from_utf8_lossy(&out.stderr);
        assert_eq!(found.matches("error[").count(), 1, "{program}\n{found}");
        for message in messages {
            assert!(found.contains(message), "{program}\n{found}");
        }
    };
    once(
        "const A: usize = A + 1;",
        &["error[P0337]: `A` needs its own value"],
    );
    once(
        "const LEADS: usize = B;
const A: usize = C * 2;
const B: usize = A + 1;
const C: usize = B;",
        &[
            "error[P0337]: `A` needs its own value",
            "`A` needs `C`, which needs `B`, which needs `A`",
        ],
    );
    once(
        "#[derive(Literal)]
struct S { b: [u8; C] }
const W: S = S { b: [0; C] };
const C: usize = W.b.len() + 1;",
        &["error[P0337]: `W` needs its own value"],
    );
    once(
        "struct Page {}
impl Page { const SIZE: usize = Page::HALF * 2; const HALF: usize = Page::SIZE / 2; }",
        &["`Page::SIZE` needs `Page::HALF`, which needs `Page::SIZE`"],
    );
    once(
        "#[derive(Literal)]
struct Node { next: Link }
#[derive(Literal)]
enum Link { End, Next(Static<Node>) }
static A: Node = Node { next: Link::Next(B) };
static B: Node = Node { next: Link::Next(A) };",
        &["error[P0337]: `A` needs its own value"],
    );
    once(
        "struct S { b: [u8; C] }
const C: usize = size_of<S>();",
        &[
            "error[P0337]: `C` needs its own value",
            "`C` needs the size of `S`, which needs `C`",
        ],
    );
    once(
        "struct Page { rows: [u8; Page::ROWS] }
impl Page { const ROWS: usize = size_of<Self>() + 1; }",
        &["`Page::ROWS` needs the size of `Page`, which needs `Page::ROWS`"],
    );
    once(
        "struct S { b: [u8; size_of<S>() + 1] }",
        &["error[P0337]: `S` needs its own size"],
    );
    once(
        "struct A { b: [u8; size_of<B>()] }
struct B { a: [A; align_of<A>()] }",
        &[
            "error[P0337]: `A` needs its own size",
            "the size of `A` needs the size of `B`, which needs the size of `A`",
        ],
    );
}

/// What a size is asked of is a type like any other.
#[test]
fn a_size_in_an_array_length_names_a_type() {
    for (length, code) in [
        ("size_of<Option<u8, u8>>()", "P0201"),
        ("size_of<Gone>()", "P0100"),
        ("size_of<u8, u8>()", "P0201"),
        ("size_of()", "P0334"),
    ] {
        let program = format!("struct S {{ b: [u8; {length}] }} fn main() {{}}");
        refused(&program, code, "");
    }
}

/// `const.impl`: a type may name a constant of an implementation, also one
/// that is declared later, and of the type itself.
#[test]
fn a_type_names_a_constant_of_an_implementation() {
    runs(
        "type Leaf = Page;
struct Page { header: [u8; Page::HEADER], body: [u32; Page::ROWS.len() * 2] }
impl Page {
    pub const HEADER: usize = Self::ALL - 4092;
    const ALL: usize = 4096;
    const ROWS: [u8; Self::HEADER] = [1, 2, 3, 4];
    fn first(&self) -> [u8; Self::HEADER] { self.header }
}
struct Ring<const N: usize> { at: [u8; N] }
fn of_leaf(r: Ring<Leaf::HEADER>, bytes: Ring<{ FOUR * 2 }>) -> usize {
    r.at.len() + bytes.at.len()
}
const TWICE: usize = Page::HEADER * 2;
const FOUR: usize = (u8::MAX / 64) as usize + 1;
fn main() -> u32 {
    let page = Page { header: [7; Page::HEADER], body: [1; TWICE] };
    let first = page.first();
    let bytes = of_leaf(Ring { at: first }, Ring { at: [0; 8] });
    let all = bytes.wrapping_add(page.body.len());
    if all == 20 { 42 } else { 1 }
}",
    );
    let page = "mod page {
    pub struct Page {}
    impl Page {
        pub const SIZE: usize = 4;
        const HIDDEN: usize = 4;
        pub const WIDE: u32 = 4;
        pub const ROWS: [usize; 2] = [0; 2];
        const OWN: usize = 1;
        pub fn new() -> Self { Page {} }
    }
}
use page::Page;
";
    for (rest, code, message) in [
        (
            "struct S { b: [u8; Page::GONE] }",
            "P0203",
            "`Page` has no constant `GONE`",
        ),
        (
            "struct S { b: [u8; Page::new] }",
            "P0203",
            "`Page` has no constant `new`",
        ),
        (
            "const A: usize = usize::GONE;",
            "P0203",
            "`usize` has no constant `GONE`",
        ),
        (
            "struct S { b: [u8; Page::HIDDEN] }",
            "P0204",
            "the constant `HIDDEN` is not visible here",
        ),
        (
            "struct S { b: [u8; Page::WIDE] }",
            "P0200",
            "expected `usize`, found `u32`",
        ),
        (
            "struct S { b: [u8; Page::ROWS[2]] }",
            "P0207",
            "`Page::ROWS[2]` is out of bounds",
        ),
        (
            "struct S { b: [u8; Page::SIZE - 5] }",
            "P0207",
            "`4 - 5` overflows `usize`",
        ),
    ] {
        refused(&format!("{page}{rest}\nfn main() {{}}"), code, message);
    }
}

/// `const.local`: a constant or a static of a block is in scope in the whole
/// block, and one name may stand for another value in the next.
#[test]
fn a_block_declares_constants_and_statics() {
    runs(
        "const SIZE: usize = 2;
fn table(i: usize) -> u32 needs(@(i < 4)) {
    static SQUARES: [u32; SIZE] = [0, 1, LAST - 5, LAST];
    const SIZE: usize = 4;
    const LAST: u32 = 9;
    SQUARES[i]
}
fn shadow(on: bool) -> usize {
    let outer: [u8; SIZE] = [0; SIZE];
    let inner = if on {
        const SIZE: usize = 3;
        let of_block: [u8; SIZE] = [0; 3];
        of_block.len()
    } else {
        const SIZE: usize = 5;
        SIZE
    };
    outer.len().wrapping_mul(10).wrapping_add(inner)
}
fn main() -> u32 {
    if shadow(true) != 23 || shadow(false) != 25 { return 1; }
    table(3).wrapping_add(table(2)).wrapping_add(29)
}",
    );
}

/// A constant of a block is a pattern, the end of a loop and a const argument
/// too, and one of a `prop` stands before its condition.
#[test]
fn a_constant_of_a_block_is_used_as_any_other() {
    runs(
        "struct Ring<const N: usize> { at: [u8; N] }
prop Small(x: u32) {
    Low => {
        const TOP: u32 = 3;
        x < TOP
    },
}
fn digit(x: u32) -> (r: u32) gives(@(r <= 9)) {
    const LOW: u32 = 3;
    const HIGH: u32 = 9;
    match x {
        LOW => 1,
        HIGH => 2,
        _ => if x < HIGH { x } else { HIGH },
    }
}
fn sum(n: u32) -> u32 {
    const END: u32 = 8;
    let mut i = 0;
    let mut s = 0u32;
    while i < END { s = s.wrapping_add(n); i += 1; }
    for j in 0..END { s = s.wrapping_add(j); }
    s
}
fn ring() -> usize {
    const LEN: usize = 4;
    let r: Ring<LEN> = Ring { at: [0; LEN] };
    r.at.len()
}
fn proven(x: u32) -> u32 needs(@(Small(x))) { x }
fn main() -> u32 {
    if ring() != 4 || digit(3) != 1 || digit(9) != 2 || digit(12) != 9 { return 1; }
    let small: @(Small(2)) = Small::Low @ _;
    sum(1).wrapping_add(proven(2)).wrapping_add(4)
}",
    );
}

/// A generic function's static names nothing of an instance, so that all of
/// them can use one.
#[test]
fn a_generic_function_has_a_static() {
    runs(
        "fn bytes<T>(_x: T) -> Static<u32> {
    static ONE: u32 = 21;
    ONE
}
fn main() -> u32 {
    let (a, b) = (bytes(1u8), bytes(2u64));
    a.*.wrapping_add(b.*)
}",
    );
}

/// `Self` in a constant of a block is the type of the `impl` around it, where
/// that is one type. A closure's block may have constants too.
#[test]
fn a_constant_of_a_block_names_self_and_others() {
    runs(
        "use std::mem::size_of;
#[derive(Copy, Literal)]
struct Page { at: u32, len: u32 }
trait Sized { fn bytes(&self) -> usize; }
impl Page {
    const LEN: u32 = 8;
    fn first() -> u32 {
        const START: Self = Self { at: 4, len: Self::LEN };
        const LEN: u32 = START.len * 2;
        START.at + LEN
    }
}
impl Sized for Page {
    fn bytes(&self) -> usize {
        const BYTES: usize = size_of<Self>();
        let of: [u8; BYTES] = [0; 8];
        of.len()
    }
}
fn main() -> u32 {
    let add = |x: u32| -> u32 {
        const MORE: u32 = 14;
        x.wrapping_add(MORE)
    };
    let page = Page { at: 0, len: 0 };
    if page.bytes() != 8 { return 1; }
    add(Page::first()).wrapping_add(8)
}",
    );
}

/// A closure uses the constants of the blocks around it, in its types and in
/// closures inside it too, and does not capture them.
#[test]
fn a_closure_uses_the_constants_around_it() {
    runs(
        "use std::mem::size_of;
struct Page { a: u32, b: u32 }
trait Bytes { fn bytes(&self) -> usize; }
impl Bytes for Page {
    fn bytes(&self) -> usize {
        const EACH: usize = size_of<Self>();
        let times = |n: usize| -> usize { n.wrapping_mul(EACH) };
        times(2)
    }
}
fn apply(f: |u32| -> u32, x: u32) -> u32 { f(x) }
fn nested(x: u32) -> u32 {
    let outer = |x: u32| -> u32 {
        const IN: u32 = OUT + 1;
        let inner = |y: u32| -> u32 { y.wrapping_add(IN).wrapping_add(OUT) };
        inner(x)
    };
    const OUT: u32 = 2;
    outer(x)
}
fn main() -> u32 {
    const LEN: usize = LAST + 1;
    const LAST: usize = 1;
    static TEN: [u32; LEN] = [3, 7];
    let same = |xs: [u32; LEN]| -> [u32; LEN] { xs };
    let sum = |x: u32| -> u32 { TEN[0].wrapping_add(TEN[LAST]).wrapping_add(x) };
    let pointer: fn(u32) -> u32 = |x| x.wrapping_add(TEN[0]);
    let shadowed = {
        const LAST: u32 = 4;
        apply(|x| x.wrapping_add(LAST), 1)
    };
    let page = Page { a: 1, b: 2 };
    if page.bytes() != 16 { return 1; }
    let two = same([1, 2]);
    let parts = two[LAST].wrapping_add(shadowed).wrapping_add(pointer(2));
    sum(parts).wrapping_add(nested(1)).wrapping_add(14)
}",
    );
}

/// A constant of a logical type in a block is one for proofs.
#[test]
fn a_block_declares_a_constant_for_proofs() {
    runs(
        "fn small(n: u32) -> (r: u32) needs(@(n < 10)) gives(@(r < 20)) {
    const HIGH: Nat = 10;
    prove!(n < HIGH);
    n + 10
}
fn main() -> u32 { small(9) + 23 }",
    );
}

/// Such a constant has one value for the whole program.
#[test]
fn a_constant_of_a_block_names_nothing_of_a_call() {
    for (function, message) in [
        (
            "fn f(n: usize) -> usize { const M: usize = n; M }",
            "a constant cannot use the parameter `n`",
        ),
        (
            "fn f() -> usize { let n = 3; const M: [u8; n] = [0; 3]; M.len() }",
            "a constant cannot use the local `n`",
        ),
        (
            "fn f<T>() -> usize { const M: usize = std::mem::size_of<T>(); M }",
            "a constant in a function cannot use its generic parameter `T`",
        ),
        (
            "fn f<const N: usize>() -> usize { static M: [u8; N] = [0; N]; 0 }",
            "a static in a function cannot use its generic parameter `N`",
        ),
        (
            "struct S<T> { t: T }
impl<T> S<T> { fn f() -> usize { const M: usize = std::mem::size_of<T>(); M } }",
            "a constant in a function cannot use the generic parameter `T` of the `impl` around it",
        ),
        (
            "struct S<T> { t: T }
impl<T> S<T> { fn f() -> usize { const M: usize = std::mem::size_of<Self>(); M } }",
            "a constant in a function cannot use this `Self`",
        ),
        (
            "trait Tr { fn f(&self) -> usize { const M: usize = std::mem::size_of<Self>(); M } }",
            "a constant in a function cannot use this `Self`",
        ),
        (
            "fn f() -> u32 { static mut M: u32 = 0; 0 }",
            "a function cannot declare a `static mut`",
        ),
    ] {
        refused(&format!("{function}\nfn main() {{}}"), "P0132", message);
    }
    refused(
        "fn f() -> u32 { { const M: u32 = 1; } M }\nfn main() {}",
        "P0100",
        "`M`",
    );
    refused(
        "fn f() -> u32 { const M: u32 = 1; const M: u32 = 2; M }\nfn main() {}",
        "P0101",
        "`M`",
    );
    refused(
        "fn f() -> u32 { const M: u32 = N + 1; const N: u32 = M; M }\nfn main() {}",
        "P0337",
        "`M`",
    );
}

/// `const.eval`: what an initializer gives has a limit.
#[test]
fn a_constant_takes_at_most_256_mib() {
    refused(
        "const HUGE: [u8; 268435457] = [0; 268435457]; fn main() {}",
        "P0901",
        "the value of `HUGE` takes more than 256 MiB",
    );
    refused(
        "static HUGE: [[u64; 65536]; 513] = [[1; 65536]; 513]; fn main() {}",
        "P0901",
        "its initializer gives 268959744 bytes",
    );
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        "const MOST: [u8; 268435456] = [0; 268435456]; fn main() {}",
    );
    assert!(w.run(&["check", "main.prvb"]).status.success());
}

#[test]
fn made_statics_start_with_the_returned_bytes() {
    runs(
        "use std::sync::{Atomic, Relaxed};
struct Stats { hits: [Atomic<u32>; 2] }
static STATS: Stats = Stats { hits: [Atomic::new(20), Atomic::new(22)] };
fn main() -> u32 needs(Globals) {
    STATS.hits[0].load(Relaxed {}).wrapping_add(STATS.hits[1].load(Relaxed {}))
}",
    );
}

#[test]
fn made_data_can_store_a_function_address() {
    runs(
        "use std::sync::Atomic;
fn answer() -> u32 { 42 }
struct Saved { state: Atomic<u32>, run: fn() -> u32 }
const fn keep(f: fn() -> u32) -> Saved { Saved { state: Atomic::new(0), run: f } }
static CALLBACK: Saved = keep(answer);
fn main() -> u32 needs(Globals) {
    let f = CALLBACK.run;
    f()
}",
    );
}

#[test]
fn a_made_static_cannot_hide_a_root() {
    refused(
        "use std::sync::Atomic;
struct Hidden { count: Atomic<u32>, key: Option<Globals> }
const fn hidden() -> Hidden { Hidden { count: Atomic::new(7), key: None } }
static SECRET: Hidden = hidden();",
        "P0225",
        "Globals",
    );
}

#[test]
fn a_loop_makes_the_initial_table() {
    runs(
        "struct Table { sizes: [u32; 8] }
const fn powers() -> Table {
    let mut t = Table { sizes: [1u32; 8] };
    let mut i = 0usize;
    while i < 7 { t.sizes[i + 1] = t.sizes[i].wrapping_mul(2); i += 1; }
    t
}
static mut TABLE: Table = powers();
fn main() -> u32 needs(Globals) {
    let Some(slot) = TABLE.acquire() else { return 1; };
    let powers = slot.get().sizes;
    TABLE.release(slot);
    powers[1].wrapping_add(powers[3]).wrapping_add(powers[5])
}",
    );
}

#[test]
fn made_data_preserves_text_tags_and_zero_sized_fields() {
    runs(
        "struct Saved { unit: (), answer: Option<u32>, name: Static<str> }
const fn make() -> Saved { Saved { unit: (), answer: Some(40), name: \"ok\" } }
static mut SAVED: Saved = make();
fn main() -> u32 needs(Globals) {
    let Some(slot) = SAVED.acquire() else { return 1; };
    let n = slot.get().answer;
    let len = slot.get().name.len();
    SAVED.release(slot);
    if len != 2 { return 1; }
    match n { Some(v) => v.wrapping_add(2), None => 0 }
}",
    );
}

#[test]
fn a_static_initializer_has_no_globals() {
    refused(
        "const fn one() -> u32 needs(&Globals) { 1 }
static mut ONE: u32 = one();",
        "P0224",
        "Globals",
    );
}

#[test]
fn a_made_value_and_its_contract_are_hidden_from_proofs() {
    let source = "use std::sync::Atomic;
struct Stats { hits: Atomic<u64>, limit: u32 }
const fn stats() -> (s: Stats) gives(@(s.limit === 3)) { Stats { hits: Atomic::new(0), limit: 3 } }
static STATS: Stats = stats();
fn limit() -> (r: u32) needs(&Globals) gives(@(r === 3)) { STATS.limit }";
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    let message = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && message.contains("r === 3"),
        "{message}"
    );
}

#[test]
fn made_float_literals() {
    runs(
        "const fn make() -> f64 { 1.5 }
static mut X: f64 = make();
fn main() -> u32 needs(Globals) {
    let Some(s) = X.acquire() else { return 1; };
    let bits = s.get().to_bits();
    X.release(s);
    if bits == 0x3ff8_0000_0000_0000 { 42 } else { 2 }
}",
    );
}

#[test]
fn made_nested_float_literal() {
    runs(
        "const fn make() -> Option<f32> { Some(1.5) }
static mut X: Option<f32> = make();
fn main() -> u32 needs(Globals) {
    let Some(s) = X.acquire() else { return 1; };
    let n = s.get();
    X.release(s);
    match n { Some(v) => if v.to_bits() == 0x3fc00000 { 42 } else { 2 }, None => 3 }
}",
    );
}

#[test]
fn made_float_payloads_and_zero_signs() {
    runs(
        "struct Pair { a: f32, b: f64, c: f32, d: f64 }
const fn make() -> Pair { Pair {
    a: f32::from_bits(0x7fc12345), b: f64::from_bits(0xfff8_0000_0000_0042),
    c: -0.0, d: -0.0
} }
static mut X: Pair = make();
fn main() -> u32 needs(Globals) {
    let Some(s) = X.acquire() else { return 1; };
    let ok = s.get().a.to_bits() == 0x7fc12345 && s.get().b.to_bits() == 0xfff8_0000_0000_0042
        && s.get().c.to_bits() == 0x80000000 && s.get().d.to_bits() == 0x8000_0000_0000_0000;
    X.release(s);
    if ok { 42 } else { 2 }
}",
    );
}

#[test]
fn made_nested_enums_and_character() {
    runs(
        "const fn make() -> Option<Option<(char, bool)>> { Some(Some(('λ', true))) }
static mut X: Option<Option<(char, bool)>> = make();
fn main() -> u32 needs(Globals) {
    let Some(s) = X.acquire() else { return 1; };
    let n = s.get();
    X.release(s);
    match n { Some(Some((c, b))) => if c == 'λ' && b { 42 } else { 2 }, _ => 3 }
}",
    );
}

#[test]
fn made_handles_to_a_plain_static() {
    runs(
        "static DATA: [u32; 2] = [20,22];
const fn make() -> (Static<[u32; 2]>, Static<[u32]>) { (DATA, DATA) }
static mut X: (Static<[u32; 2]>, Static<[u32]>) = make();
fn main() -> u32 needs(Globals, Abort) {
    let Some(s) = X.acquire() else { return 1; };
    let (a,b) = (s.get().0, s.get().1);
    X.release(s);
    if b.get().len() == 2 { a.get()[0].wrapping_add(b.get()[1]) } else { 2 }
}",
    );
}

#[test]
fn made_depth_error_counts_recursion() {
    refused(
        "const fn pick(n: u32) -> u32 { if n == 0 { pick(0) } else { n } }
static mut L: u32 = pick(0);",
        "P0330",
        "while calling `pick` (511 calls)",
    );
}

#[test]
fn made_union_bytes() {
    runs(
        "#[repr(C)]
union Choice { A(u32), B([u8; 4]) }
const fn make() -> Choice { Choice::B([1, 42, 3, 4]) }
static mut X: Choice = make();
fn main() -> u32 needs(Globals) {
    let Some(s) = X.acquire() else { return 1; };
    let n: u8 = s.get().common(1);
    X.release(s);
    if n == 42 { 42 } else { 2 }
}",
    );
}

#[test]
fn made_depth_error_bounds_mutual_recursion() {
    refused(
        "const fn a() -> u32 { b() }
const fn b() -> u32 { a() }
static mut L: u32 = a();",
        "P0330",
        "(503 calls omitted)",
    );
}

#[test]
fn made_unwritten_block() {
    runs(
        "use std::mem::MemBlock;
const fn make() -> MemBlock<32, 8> { MemBlock::UNINIT }
static mut X: MemBlock<32, 8> = make();
fn main() -> u32 needs(Globals, Heap, Abort) {
    let Some(mut s) = X.acquire() else { return 1; };
    using <_b> *s.get_mut() as _q { }
    X.release(s);
    42
}",
    );
}

#[test]
fn array_block_runs_even_without_runtime_elements() {
    for (params, len) in [("", "0"), ("<const N: usize>", "N"), ("<T>", "3")] {
        refused(
            &format!(
                "use std::ops::abort;
const fn fail() -> u32 needs(&Abort) {{ abort() }}
fn unused{params}() -> [u32; {len}] {{ [const {{ fail() }}; {len}] }}
fn main() {{}}"
            ),
            "P0330",
            "array initializer aborts",
        );
    }
}

#[test]
fn array_block_cannot_create_its_own_proof() {
    refused(
        "struct W { n: u32, ok: @(false) }
const fn f() -> W {
    let a = [const { f() }; 1];
    let h: @(false) = a[0].ok;
    W { n: 0, ok: h }
}
fn main() {}",
        "P0330",
        "itself",
    );
}

#[test]
fn array_block_cannot_skip_an_unprovable_element() {
    for (params, len) in [("", "0"), ("<const N: usize>", "N"), ("<T>", "2")] {
        refused(
            &format!(
                "struct W {{ n: u32, ok: @(false) }}
const fn impossible() -> W {{ impossible() }}
fn unused{params}() -> [W; {len}] {{ [const {{ impossible() }}; {len}] }}
fn main() {{}}"
            ),
            "P0330",
            "array initializer exceeds the evaluation depth limit",
        );
    }
}

#[test]
fn array_block_examples() {
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages/const-fn");
    let mut count = 0;
    let mut errors = String::new();
    for entry in std::fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap();
        // std does not yet export Mutex. Exercise the same Copy boundary
        // with a local non-Copy element below. Two fixtures still spell
        // the type arguments with ::. Check those separately in current syntax.
        if !name.starts_with("array-")
            || name.starts_with("array-of-a-closed-parameter.")
            || name.starts_with("array-of-a-hidden-type.")
            || name.starts_with("array-of-locks.")
            || name.starts_with("array-without-const.")
        {
            continue;
        }
        let case: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let w = workspace::Workspace::new();
        w.write(
            "main.prvb",
            case["files"]["app/main.prvb"].as_str().unwrap(),
        );
        let out = w.run(&["check", "main.prvb"]);
        let text = String::from_utf8_lossy(&out.stderr);
        let ok = match case["error"]["contains"].as_str() {
            None => out.status.success(),
            Some(why) => !out.status.success() && text.contains(why),
        };
        if !ok {
            errors.push_str(&format!("{name}\n{text}\n"))
        }
        count += 1;
    }
    assert_eq!(count, 6);
    assert!(errors.is_empty(), "{errors}");
}

#[test]
fn array_block_entry_must_be_closed() {
    for param in ["T", "T: Closed"] {
        refused(
            &format!(
                "struct Empty<{param}> {{ ok: @(size_of<T>() == 0) }}
const fn empty<{param}>() -> Empty<T> {{
    if size_of<T>() == 0 {{ Empty {{ ok: _ }} }} else {{ loop {{}} }}
}}
fn claim<{param}>() -> [Empty<T>; 1] {{ [const {{ empty<T>() }}; 1] }}
fn main() {{}}"
            ),
            "P0330",
            "`T`",
        );
    }
}

#[test]
fn array_block_cannot_prove_a_run_result() {
    refused(
        "const fn seed() -> u32 { 7 }
fn claim() -> (a: [u32; 1]) gives(@(a[0] === 7)) { [const { seed() }; 1] }
fn main() {}",
        "P0312",
        "guarantee",
    );
}

#[test]
fn array_block_requires_marker_for_noncopy() {
    refused(
        "struct Entry { n: u32 }
const fn make() -> Entry { Entry { n: 7 } }
fn table() -> [Entry; 2] { [make(); 2] }
fn main() {}",
        "P0225",
        "Copy",
    );
}

#[test]
fn array_block_bytes_are_independent() {
    runs(
        "struct Entry { n:u32 }
const fn make() -> Entry { Entry { n: 20 } }
fn fill<const N: usize>() -> [Entry; N] { [const { make() }; N] }
fn main() -> u32 {
    let mut a = fill<2>();
    a[0].n = 22;
    a[0].n.wrapping_add(a[1].n)
}",
    );
}
