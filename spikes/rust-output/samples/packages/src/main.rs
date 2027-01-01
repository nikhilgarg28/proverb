use crate::shapes::side::equal;
use crate::shapes::{Area, square};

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
    if std::env::args().nth(1).as_deref() == Some("areas") {
        areas();
        return std::process::ExitCode::SUCCESS;
    }
    std::process::ExitCode::from(run() as u8)
}

#[cfg_attr(test, test)]
fn areas() {
    assert!(square(3).size() == 9);
}

#[path = "shapes/lib.rs"]
mod shapes;

#[cfg(panic = "unwind")]
compile_error!("Proverb requires panic = abort in the workspace root");
