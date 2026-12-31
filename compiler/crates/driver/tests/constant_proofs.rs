//! Constants that are a proof, or that hold one (`const.proof`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const NON_ZERO: &str = "#[derive(Literal)]
struct NonZero { v: u32, ok: @(v != 0) }
";

fn with(rest: &str) -> String {
    format!("{NON_ZERO}{rest}")
}

/// Its proof is found where the constant is declared, and gives code that
/// uses it what the struct says.
#[test]
fn a_constant_holds_a_proof_of_its_own_fields() {
    runs(&with(
        "const TWO: NonZero = NonZero { v: 2, ok: _ };
const THREE: NonZero = NonZero { v: TWO.v + 1, ok: _ };
fn half(n: u32) -> u32 { let two = TWO; n / two.v by two.ok }
fn part(n: u32) -> u32 { n / TWO.v }
fn known() -> (r: NonZero) gives(@(r.v === 3)) { THREE }
fn main() -> u32 { if half(40) == 20 && part(38) == 19 && known().v == 3 { 42 } else { 1 } }",
    ));
}

#[test]
fn a_constant_is_a_proof() {
    runs(
        "struct Header { kind: u32, len: u32 }
const HEADER_IS_8: @(size_of<Header>() == 8) = _;
fn main() -> u32 { 42 }",
    );
}

/// Outside its module the constant is used as it is, with its proof.
#[test]
fn a_constant_with_private_fields_goes_into_another_one() {
    runs(
        "mod inner {
    #[derive(Literal)]
    pub struct NonZero { v: u32, ok: @(v != 0) }
    impl NonZero {
        pub fn get(&self) -> u32 { self.v }
        pub const TEN: Self = Self { v: 10, ok: _ };
    }
    pub logic fn two_is_not_zero() -> @(2 != 0) { _ }
    pub const TWO: NonZero = NonZero { v: 2, ok: two_is_not_zero() };
    pub const PAIR: (NonZero, NonZero) = (TWO, NonZero::TEN);
}
use inner::{NonZero, PAIR, TWO};
fn main() -> u32 {
    const LOCAL: NonZero = TWO;
    let twos = TWO.get() == 2 && PAIR.0.get() == 2 && LOCAL.get() == 2;
    if twos && PAIR.1.get() == 10 && NonZero::TEN.get() == 10 { 42 } else { 1 }
}",
    );
}

#[test]
fn a_false_proof_is_refused_where_the_constant_is_declared() {
    refused(
        &with(
            "const ZERO: NonZero = NonZero { v: 0, ok: _ };
fn main() {}",
        ),
        "P0312",
        "no fact in scope proves what this needs",
    );
}

/// Whether a struct's values hold a proof decides what a constant of it is,
/// also where the constant's own declaration stays as it was.
#[test]
fn an_edit_of_the_struct_checks_its_constants_again() {
    let w = workspace::Workspace::new();
    let check = |fields: &str, value: &str| {
        w.write(
            "main.prvb",
            format!(
                "#[derive(Literal)]
struct Count {{ v: u32{fields} }}
#[derive(Literal)]
struct Named {{ count: Count }}
const ONE: Count = {value};
const NAMED: Named = Named {{ count: ONE }};
fn main() -> u32 {{ NAMED.count.v }}"
            ),
        );
        let out = w.run(&["check", "main.prvb"]);
        let text = String::from_utf8_lossy(&out.stderr).into_owned();
        (out.status.success(), text)
    };
    let steps = [
        ("", "Count { v: 1 }", true),
        (", ok: @(v != 0)", "Count { v: 1 }", false),
        (", ok: @(v != 0)", "Count { v: 1, ok: _ }", true),
        (", ok: @(v == 0)", "Count { v: 1, ok: _ }", false),
        (", ok: @(v < 2)", "Count { v: 1, ok: _ }", true),
        ("", "Count { v: 1, ok: _ }", false),
        ("", "Count { v: 1 }", true),
    ];
    for (fields, value, ok) in steps {
        let (passed, text) = check(fields, value);
        assert_eq!(passed, ok, "{fields} {value}\n{text}");
        assert!(!text.contains("P0300"), "{fields} {value}\n{text}");
    }
}
