//! Constants of traits and of generic implementations (`const.trait`,
//! `const.impl`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

/// A generic function reads the constant that its type gives, a default where
/// the implementation has none, and its callers prove what they get.
#[test]
fn a_generic_function_reads_the_constants_of_its_type() {
    runs(
        "trait Block {
    const SIZE: u32;
    const FRAME: u32 = Self::SIZE;
    const LOUD: bool = true;
}
struct A {}
struct B {}
struct Nested<T> { t: T }
impl Block for A { const SIZE: u32 = 7; }
impl Block for B { const SIZE: u32 = 20; const FRAME: u32 = 28; const LOUD: bool = false; }
impl<T: Block> Block for Nested<T> { const SIZE: u32 = T::SIZE; }
fn frame<T: Block>() -> (r: u32) gives(@(r === T::FRAME)) { T::FRAME }
fn loud<T: Block>(_t: &T) -> u32 { if <T as Block>::LOUD { 1 } else { 0 } }
fn main() -> u32 {
    let a = frame<A>();
    prove!(a === 7);
    let b = frame<B>();
    prove!(b === 28);
    let nested = frame<Nested<A>>();
    prove!(nested === 7);
    let (x, y) = (A {}, B {});
    let loud = loud(&x).wrapping_sub(loud(&y));
    a.wrapping_add(b).wrapping_add(nested).wrapping_sub(loud).wrapping_add(1)
}",
    );
}

/// The constant of a known type is a value as any other: in constants,
/// statics, array lengths and sizes, wherever it is declared.
#[test]
fn a_trait_constant_of_a_known_type_is_a_value() {
    runs(
        "const SUM: u32 = <A as Block>::SIZE + B::SIZE;
static KEPT: u32 = C::SIZE;
struct T { at: [u8; C::WIDTH], more: [u8; <A as Block>::HALF] }
const BYTES: usize = size_of<T>();
trait Block {
    const SIZE: u32 = 4 + 2;
    const WIDTH: usize;
    const HALF: usize = Self::WIDTH / 2;
}
struct A {}
struct B {}
struct C {}
impl Block for A { const SIZE: u32 = 5; const WIDTH: usize = 16; }
impl Block for B { const WIDTH: usize = A::HALF; }
impl Block for C { const SIZE: u32 = B::SIZE + 1; const WIDTH: usize = 2 * B::WIDTH; }
fn main() -> u32 {
    prove!(A::SIZE === 5);
    prove!(C::SIZE === 7);
    if BYTES == 24 { SUM.wrapping_add(KEPT).wrapping_add(24) } else { 1 }
}",
    );
}

/// A constant of a generic implementation is worked out for each type, and
/// proofs know what it comes to.
#[test]
fn a_constant_of_a_generic_implementation_depends_on_its_parameters() {
    runs(
        "trait Int { const BITS: u32; }
struct Word {}
impl Int for Word { const BITS: u32 = 32; }
struct Pad<C> { c: C }
impl<C: Int> Pad<C> { const SIZE: u32 = C::BITS; }
struct Ring<const N: usize> { at: [u8; N] }
impl<const N: usize> Ring<N> {
    pub const HALF: usize = N / 2;
    pub const WIDE: bool = N > 8;
    pub const EITHER: bool = N > 8 || N == 2;
    pub const PICK: u32 = if Self::WIDE { 1 } else if N == 4 { 2 } else { 3 };
    pub const BITS: usize = if N <= 1000 { N * 8 } else { 0 };
}
fn main() -> u32 {
    let size = Pad<Word>::SIZE;
    prove!(size === 32);
    let half = Ring<16>::HALF;
    prove!(half === 8);
    if Ring<4>::WIDE || !Ring<2>::EITHER || Ring<16>::BITS != 128 { return 1; }
    let picks = Ring<16>::PICK.wrapping_add(Ring<4>::PICK).wrapping_add(Ring<5>::PICK);
    size.wrapping_add(picks).wrapping_add(4)
}",
    );
}

/// What a trait gives by default is not known of a type that may give its
/// own.
#[test]
fn a_default_is_not_known_in_generic_code() {
    refused(
        "trait Block { const SIZE: u32 = 2; }
fn size<T: Block>() -> (r: u32) gives(@(r === 2)) { T::SIZE }
fn main() {}",
        "P0312",
        "cannot prove the function's guarantee",
    );
}

#[test]
fn an_implementation_gives_what_its_trait_declares() {
    let with = |body: &str| {
        format!(
            "trait Block {{ const SIZE: u32; }}\nstruct A {{}}\nimpl Block for A {{ {body} }}\nfn main() {{}}"
        )
    };
    refused(&with(""), "P0225", "is missing `SIZE`");
    refused(&with("const SIZE: u64 = 3;"), "P0200", "");
    refused(&with("const SIZE: u32 = true;"), "P0200", "");
    refused(
        &with("const SIZE: u32 = 1; const MORE: u32 = 1;"),
        "P0112",
        "MORE",
    );
}

/// No constant needs its own value, whether the types are known or not.
#[test]
fn a_trait_constant_never_needs_its_own_value() {
    let known = "trait Block { const SIZE: u32; }
struct A {}
struct B {}
impl Block for A { const SIZE: u32 = B::SIZE; }
impl Block for B { const SIZE: u32 = A::SIZE; }
fn main() {}";
    refused(known, "P0337", "`A::SIZE` needs its own value");
    let defaults = "trait Block { const SIZE: u32 = Self::WIDE; const WIDE: u32 = Self::SIZE; }
fn main() {}";
    refused(defaults, "P0337", "needs its own value");
    let generic = "trait Block { const SIZE: u32; }
struct P<T> { t: T }
struct Q<T> { t: T }
impl<T> Block for P<T> { const SIZE: u32 = Q<T>::SIZE; }
impl<T> Block for Q<T> { const SIZE: u32 = P<T>::SIZE; }
fn main() {}";
    refused(generic, "P0337", "needs its own value");
}

/// An implementation may refer to itself through an associated type, so an
/// initializer in generic code names no constant through one
/// (`const.impl.projected`).
#[test]
fn an_initializer_names_no_constant_through_an_associated_type() {
    let with = |rest: &str| {
        format!(
            "trait Int {{ const BITS: u32; type Unsigned: Int; }}
struct Pad<C> {{ c: C }}
struct Wide<C> {{ c: C }}
impl<C: Int> Pad<C> {{ const SIZE: u32 = C::BITS; }}
{rest}
fn main() {{}}"
        )
    };
    let through = "may not depend on an associated type";
    for initializer in ["<C::Unsigned as Int>::BITS", "Pad<C::Unsigned>::SIZE"] {
        let program = with(&format!(
            "impl<C: Int> Int for Wide<C> {{ const BITS: u32 = {initializer}; type Unsigned = C; }}"
        ));
        refused(&program, "P0337", through);
    }
    // a parameter that a bound sets equal to one
    let fixed = with(
        "impl<U: Int, C: Int<Unsigned = U>> Int for Wide<(C, U)> { const BITS: u32 = U::BITS; type Unsigned = U; }",
    );
    refused(&fixed, "P0337", through);
    let default =
        "trait Int { type Unsigned: Int; const FLAG: bool = !<Self::Unsigned as Int>::FLAG; }
fn main() {}";
    refused(default, "P0337", through);
}

/// Where the implementation is known, such a constant may be named.
#[test]
fn a_known_associated_type_has_constants() {
    accepted(
        "trait Int { const BITS: u32; type Unsigned: Int; }
struct A {}
struct B {}
impl Int for A { const BITS: u32 = 32; type Unsigned = A; }
impl Int for B { const BITS: u32 = <Self::Unsigned as Int>::BITS; type Unsigned = A; }
fn main() -> u32 { if B::BITS == 32 { 0 } else { 1 } }",
    );
}
