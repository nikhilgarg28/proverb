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
fn an_initializer_calls_no_function() {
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
