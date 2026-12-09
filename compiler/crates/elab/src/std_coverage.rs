//! The declarations of the standard library that the chapter 13 path does
//! not cover yet, each with why. The standard library is checked once, as
//! a package: every declaration of it has a typed tree and elaborates, or
//! is named in `std_not_covered.txt` with the reason it stops. A listed
//! declaration is left out of each program; one that stops and is not
//! listed stops the program. The list only shrinks: the `std_coverage`
//! test fails when a listed declaration now elaborates or stops for
//! another reason (`BLESS=1` rewrites it; read the difference).

/// The list, as checked in: one declaration per line, its canonical path,
/// a tab, and why it stops.
pub const LIST: &str = include_str!("std_not_covered.txt");

/// The reason a listed declaration stops, or `None` when it is not listed.
pub fn listed(path: &str) -> Option<&'static str> {
    LIST.lines().find_map(|line| {
        let (p, why) = line.split_once('\t')?;
        (p == path).then_some(why)
    })
}
