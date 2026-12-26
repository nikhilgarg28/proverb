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
    if parts && lengths && table()[3] == 5 {{ 42 }} else {{ 1 }}
}}"
    ));
}

/// `const.eval`: only the branch taken is worked out, and both are checked.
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
