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
static mut COUNT: u32 = {initializer};
fn main() {{}}"
        )
    };
    refused(&program("five()"), "P0330", "a call is not a constant");
    refused(
        &program("if true { 1 } else { 2 }"),
        "P0330",
        "control flow is not a constant",
    );
    refused(&program("LIMIT"), "P0330", "the name of a static is not");
}
