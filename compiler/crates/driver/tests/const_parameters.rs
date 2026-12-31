//! Const parameters of other types than `usize` (RFC 0211): the values that
//! their arguments have when a program runs.

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::runs;

#[test]
fn a_method_and_its_contract_name_a_bool() {
    runs(
        r#"struct Flag<const ON: bool> { n: u32 }
impl<const ON: bool> Flag<ON> {
    fn get(&self) -> (r: u32) gives(@(ON === true ==> r === self.n)) { if ON { self.n } else { 0 } }
}
fn main() -> u32 {
    let f: Flag<true> = Flag { n: 7 };
    let g: Flag<false> = Flag { n: 9 };
    if f.get() == 7 { 42 } else { 0 }
}"#,
    );
    runs(
        r#"fn shift<const BITS: u32>(x: u64) -> (r: u64) needs(@(BITS < 64)) { x >> BITS }
fn keep<const ON: bool>(n: u32) -> (r: u32) gives(@(ON === false ==> r === 0)) { if ON { n } else { 0 } }
fn main() -> u32 {
    let a = shift<3>(16);
    let b = keep<false>(5);
    let _p: @(b === 0) = _;
    if a == 2 && b == 0 { 42 } else { 0 }
}"#,
    );
}

#[test]
fn an_argument_is_a_char_a_signed_integer_a_text_or_a_tuple() {
    runs(
        r#"fn sep<const C: char>() -> char { C }
fn off<const D: i32>() -> i32 { D }
fn name<const S: Static<str>>() -> usize { S.*.len() }
fn pair<const P: (u8, bool)>() -> u8 { P.0 }
fn main() -> u32 {
    let a = sep<'x'>();
    let b = off<-3>();
    let c = name<"north">();
    let d = pair<{ (4, true) }>();
    if a == 'x' && b == -3 && c == 5 && d == 4 { 42 } else { 0 }
}"#,
    );
}

/// A constant and the literal it stands for, and what an array or a handle
/// holds (`types.arg.const.same`).
#[test]
fn equal_arguments_are_one_type() {
    runs(
        r#"use std::mem::Static;
struct Unit<const NAME: Static<str>> { v: u32 }
fn add<const N: Static<str>>(a: Unit<N>, b: Unit<N>) -> (r: Unit<N>) needs(@(a.v + b.v < 100)) gives(@(r.v === a.v + b.v)) { Unit { v: a.v + b.v } }
const METER: Static<str> = "m";
struct Grid<const D: (u8, u8), const K: [bool; 3]> { v: u32 }
impl<const D: (u8, u8), const K: [bool; 3]> Grid<D, K> {
    fn wide(&self) -> u8 { D.0 }
    fn flag(&self) -> bool { K[1] }
}
fn main() -> u32 {
    let a: Unit<"m"> = Unit { v: 3 };
    let b: Unit<METER> = Unit { v: 4 };
    let c = add(a, b);
    let g: Grid<{ (6, 7) }, { [false, true, false] }> = Grid { v: 1 };
    if c.v == 7 && g.wide() == 6 && g.flag() { 42 } else { 0 }
}"#,
    );
}

#[test]
fn an_implementation_is_for_every_value() {
    runs(
        r#"trait Tag { fn id(&self) -> u8; }
struct T<const N: u8> {}
impl<const N: u8> Tag for T<N> { fn id(&self) -> (r: u8) { N } }
fn ask<X: Tag>(x: &X) -> u8 { x.id() }
fn main() -> u32 { let a: T<200> = T {}; let b: T<7> = T {}; if ask(&a) == 200 && ask(&b) == 7 { 42 } else { 0 } }"#,
    );
}

/// A part of a parameter, an element included, is copied out of its place.
#[test]
fn a_part_of_an_argument_is_read() {
    runs(
        r#"use std::mem::Static;
struct Unit<const NAME: Static<str>> { v: u32 }
fn add<const N: Static<str>>(a: Unit<N>, b: Unit<N>) -> (r: Unit<N>) needs(@(a.v + b.v < 100)) gives(@(r.v === a.v + b.v)) { Unit { v: a.v + b.v } }
const METER: Static<str> = "m";
struct Grid<const D: (u8, u8), const K: [bool; 3]> { v: u32 }
impl<const D: (u8, u8), const K: [bool; 3]> Grid<D, K> {
    fn wide(&self) -> u8 { D.0 }
    fn flag(&self) -> bool { K[1] }
}
fn main() -> u32 {
    let a: Unit<"m"> = Unit { v: 3 };
    let b: Unit<METER> = Unit { v: 4 };
    let c = add(a, b);
    let g: Grid<{ (6, 7) }, { [false, true, false] }> = Grid { v: 1 };
    if c.v == 7 && g.wide() == 6 && g.flag() { 42 } else { 0 }
}"#,
    );
    runs(
        r#"struct Flag<const ON: bool> { n: u32 }
fn flip<const ON: bool>(f: Flag<ON>) -> u32 { match ON { true => f.n, false => 0 } }
fn at<const D: [u8; 3]>(i: usize) -> u8 needs(@(i < 3)) { D[i] }
fn big<const N: u128, const M: i64>() -> bool { N == 170141183460469231731687303715884105727 && M == -9223372036854775808 }
fn main() -> u32 {
    let f: Flag<true> = Flag { n: 5 };
    if flip(f) == 5 && at<{ [4, 5, 6] }>(2) == 6 && big<170141183460469231731687303715884105727, -9223372036854775808>() { 42 } else { 0 }
}"#,
    );
}
