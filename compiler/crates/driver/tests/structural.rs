//! `Structural`: values with equal models are one value
//! (`types.class.structural`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const PROGRAM: &str = "use std::logical::{PartialEquiv, Equiv};

#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
struct Point { x: i64, y: usize, up: bool }

#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
enum Shape { Dot, At(Point), Letter(char), Line(Point, u8), Rest }

// Equal at run time, so the same value.
fn same<T: Structural>(a: &T, b: &T) -> (r: bool) gives(@(r ==> snap!(a) === snap!(b))) {
    if a == b {
        let one = T::identical(snap!(a), snap!(b), _);
        true
    } else {
        false
    }
}
";

#[test]
fn generic_code_learns_that_equal_values_are_the_same() {
    runs(&format!(
        "{PROGRAM}
fn main() -> u32 {{
    let p = Point {{ x: 0 - 4, y: 2, up: true }};
    let q = Point {{ x: 0 - 4, y: 2, up: true }};
    let a = Shape::At(p);
    let b = Shape::At(q);
    let c = Shape::Letter('c');
    let (n, m) = (7u8, 7u8);
    if same(&a, &b) && !same(&a, &c) && same(&n, &m) {{ 42 }} else {{ 1 }}
}}"
    ));
}

#[test]
fn generic_and_empty_types_derive_it() {
    runs(&format!(
        "{PROGRAM}
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
struct Unit {{}}
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
struct Both<A, B>(A, B);
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
enum Maybe<T> {{ No, Yes(T) }}
fn main() -> u32 {{
    let a = Maybe::Yes(Both(1u8, Unit {{}}));
    let b = Maybe::Yes(Both(1u8, Unit {{}}));
    let c = Maybe::No;
    if same(&a, &b) && !same(&a, &c) {{ 42 }} else {{ 1 }}
}}"
    ));
}

#[test]
fn a_part_that_is_not_structural_refuses_the_derive() {
    refused(
        "use std::logical::{PartialEquiv, Equiv};
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq)]
struct Plain { x: u32 }
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
struct Holds { plain: Plain }
fn main() -> u32 { 42 }",
        "P0225",
        "Structural",
    );
}
