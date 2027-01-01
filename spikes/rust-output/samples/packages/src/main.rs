use crate::shapes::side::equal;
use crate::shapes::{Area, square};
#[cfg(test)]
use crate::testing::assert;

fn sum(a: &Area, b: &Area) -> u32 {
    a.size().wrapping_add(b.size())
}

fn run() -> u32 {
    let four = square(2);
    let nine = square(3);
    if !equal(4, four.size()) {
        return 1;
    }
    sum(&four, &nine)
}

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(run() as u8)
}

#[test]
fn areas() {
    crate::testing::strict();
    assert!(square(3).size() == 9);
}

#[path = "shapes/lib.rs"]
mod shapes;
#[cfg(test)]
mod testing;
