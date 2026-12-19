//! Phase C regressions for the Chapter 13 migration: logical, charter
//! and permission behavior of the frozen legacy sources (ledger
//! M1-300..399). Each test pairs the recovered behavior with a nearby
//! program that must still reject.
use proverb_testkit::litmus;

fn accepts(source: &str) {
    if let Some(e) = litmus::report(source).all().next() {
        panic!("{source}\n{}", e.rendered);
    }
}

fn rejects(source: &str, code: &str) {
    let report = litmus::report(source);
    let errors: Vec<_> = report.all().collect();
    assert_eq!(errors.len(), 1, "{source}");
    assert_eq!(errors[0].code, code, "{}", errors[0].rendered);
}

/// M1-300 (8f0d87): a proof hole after a logical `let` sees the value
/// bound, as Core's context does (`core.ctx`), not only its type.
#[test]
fn a_hole_after_a_logical_let_knows_the_value() {
    accepts("logic fn law() -> @(0 === 0) { let zero: Nat = 0; let proof: @(zero === 0) = _; _ }");
    accepts("logic fn law(n: Nat) -> @(n === n) { let m: Nat = n; let p: @(m === n) = _; _ }");
    accepts(
        "logic fn law() -> @(true === true) { let t: bool = true; let p: @(t === true) = _; _ }",
    );
    // The value is the one bound: another value proves nothing.
    rejects(
        "logic fn law() -> @(0 === 0) { let one: Nat = 1; let proof: @(one === 0) = _; _ }",
        "P0312",
    );
    rejects(
        "logic fn law(n: Nat, k: Nat) -> @(n === n) { let m: Nat = k; let p: @(m === n) = _; _ }",
        "P0312",
    );
}

/// A charter with one stake, shared by the permission tests below.
const PIECE: &str = r#"use std::perm::Charter;

#[derive(Logical, Copy)]
enum Piece { Empty }

logic fn unique(a: Piece, b: Piece) -> @(a === b) {
    match a { Piece::Empty => match b { Piece::Empty => _ } }
}

impl Charter for Piece {
    logic fn join(a: Self, b: Self) -> Self { a }
    logic fn valid(a: Self) -> Prop { (0 === 0) }
    logic fn empty() -> Self { Piece::Empty }
    logic fn comm(a: Self, b: Self) -> @(Self::join(a, b) === Self::join(b, a)) {
        unique(Self::join(a, b), Self::join(b, a))
    }
    logic fn assoc(a: Self, b: Self, c: Self)
        -> @(Self::join(Self::join(a, b), c) === Self::join(a, Self::join(b, c))) {
        unique(Self::join(Self::join(a, b), c), Self::join(a, Self::join(b, c)))
    }
    logic fn unit(a: Self) -> @(Self::join(a, Self::empty()) === a) {
        unique(Self::join(a, Self::empty()), a)
    }
    logic fn valid_part(a: Self, b: Self, v: @(Self::valid(Self::join(a, b))))
        -> @(Self::valid(a)) {
        rewrite Self::valid(Self::join(a, b)) => (0 === 0) using prove!(Self::valid(Self::join(a, b)) === unfold!(Self::valid(Self::join(a, b))));
        rewrite Self::valid(a) => (0 === 0) using prove!(Self::valid(a) === unfold!(Self::valid(a)));
        v
    }
    logic fn valid_empty() -> @(Self::valid(Self::empty())) {
        rewrite Self::valid(Self::empty()) => (0 === 0) using prove!(Self::valid(Self::empty()) === unfold!(Self::valid(Self::empty())));
        _
    }
}

logic fn empty_is_valid<R: ?Discard + Charter>() -> @(R::valid(R::empty())) { R::valid_empty() }
logic fn take_valid_part<R: ?Discard + Charter>(a: R, b: R, v: @(R::valid(R::join(a, b))))
    -> @(R::valid(a)) { R::valid_part(a, b, v) }
logic fn concrete() -> @(Piece::valid(Piece::empty())) { empty_is_valid<Piece>() }
use std::perm::{Asset, Share};
"#;

/// M1-301 (4db8da, a634a7, b06670): a run-time function's by-value
/// parameter of a logical type (`place: Asset<Piece>`, `stake: R` with
/// `R: Charter`) is a logical parameter: a call passes the argument as a
/// term, whether it is a logical call, a logical result or a run-time
/// value read at its model. Before, any such call failed in the checker.
#[test]
fn logical_parameters_of_runtime_functions_take_terms() {
    let relay = "fn relay(place: Asset<Piece>, stake: Piece, share: Share<Piece, place, stake>)
            -> Share<Piece, place, stake> { share }";
    accepts(&format!(
        "{PIECE}{relay}
        fn main() -> u32 {{
            let (a, d) = Share::create(Piece::empty(), Piece::valid_empty());
            let d = relay(a, Piece::empty(), d);
            let v = Share::validate(&d);
            1
        }}"
    ));
    accepts(&format!(
        "{PIECE}fn relay<R: ?Discard + Charter>(place: Asset<R>, stake: R, share: Share<R, place, stake>)
            -> Share<R, place, stake> {{ share }}
        fn main() -> u32 {{
            let (a, d) = Share::create(Piece::empty(), Piece::valid_empty());
            let d = relay<Piece>(a, Piece::empty(), d);
            let v = Share::validate(&d);
            1
        }}"
    ));
    accepts(&format!(
        "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) needs(@(n === 5)) {{ x }}
        fn main() -> u32 {{ let y: u32 = 5; take(y, 1) }}"
    ));
    // The share must still be at the asset passed beside it: its type
    // names the asset (`types.param.index`).
    rejects(
        &format!(
            "{PIECE}{relay}
            fn main() -> u32 {{
                let (a, d) = Share::create(Piece::empty(), Piece::valid_empty());
                let (b, e) = Share::create(Piece::empty(), Piece::valid_empty());
                let d = relay(b, Piece::empty(), d);
                let v = Share::validate(&d);
                let w = Share::validate(&e);
                1
            }}"
        ),
        "P0200",
    );
    // A logical argument is checked against the contract as any other.
    rejects(
        &format!(
            "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) needs(@(n === 5)) {{ x }}
            fn main() -> u32 {{ take(4, 1) }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) needs(@(n === 5)) {{ x }}
            fn main() -> u32 {{ let y: u32 = 4; take(y, 1) }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) gives(@(n === 5)) {{ x }}
            fn main() -> u32 {{ take(5, 1) }}"
        ),
        "P0312",
    );
}
