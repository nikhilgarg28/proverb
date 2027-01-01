//! Laws of a trait that name its const parameters (`core.check.trait`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

const TRAITS: &str =
    "trait Base { open logic fn top() -> Nat; logic fn pos() -> @(0 < Self::top()); }
trait Paged<const N: usize>: Base {
    open logic fn start(i: Nat) -> Nat;
    logic fn inside(i: Nat, h: @(i < N)) -> @(Self::start(i) < N);
}
";

/// Two bounds on one trait differ in their numbers, and share the
/// supertrait.
#[test]
fn a_type_may_have_the_trait_at_two_numbers() {
    runs(&format!(
        "{TRAITS}
struct Whole {{}}
impl Base for Whole {{
    open logic fn top() -> Nat {{ 1 }}
    logic fn pos() -> @(0 < 1) {{ _ }}
}}
impl<const N: usize> Paged<N> for Whole {{
    open logic fn start(i: Nat) -> Nat {{ i }}
    logic fn inside(i: Nat, h: @(i < N)) -> @(i < N) {{ h }}
}}
logic fn small<T: Paged<4> + Paged<8>>(i: Nat, h: @(i < 4)) -> @(<T as Paged<4>>::start(i) < 4) {{
    <T as Paged<4>>::inside(i, h)
}}
logic fn base<T: Paged<4> + Paged<8>>() -> @(0 < T::top()) {{ T::pos() }}
fn main() -> u32 {{
    let h = small<Whole>(2, _);
    let g = base<Whole>();
    42
}}"
    ));
}

#[test]
fn the_law_at_one_number_is_not_the_law_at_another() {
    refused(
        &format!(
            "{TRAITS}
logic fn small<T: Paged<4> + Paged<8>>(i: Nat, h: @(i < 4)) -> @(<T as Paged<4>>::start(i) < 4) {{
    <T as Paged<8>>::inside(i, _)
}}
fn main() -> u32 {{ 42 }}"
        ),
        "P0312",
        "proof",
    );
}
