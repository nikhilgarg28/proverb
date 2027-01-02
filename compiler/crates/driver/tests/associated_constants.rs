//! `Type::NAME`, a constant an implementation declares (`items.impl.const`).

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::{refused, runs};

#[test]
fn a_constant_of_a_type_without_arguments_is_its_value() {
    runs(
        "struct Page { n: u32 }
impl Page { const SIZE: u32 = 42; }
fn main() -> u32 { Page::SIZE }",
    );
}

/// A type has one constant of a name, whatever its arguments, as it has one
/// method (`mod.method.clash`).
#[test]
fn two_constants_of_one_name_clash() {
    refused(
        "struct W<T> { v: T }
impl W<u32> { const K: u32 = 1; }
impl W<u64> { const K: u32 = 2; }
fn main() -> u32 { W<u64>::K }",
        "P0219",
        "`W` already has a constant `K`",
    );
}

/// `Level::Low` would name both.
#[test]
fn a_constant_and_a_variant_of_one_name_clash() {
    refused(
        "enum Level { Low, High }
impl Level { const Low: u32 = 1; }
fn main() {}",
        "P0219",
        "`Level` already has a variant `Low`",
    );
}

/// Another implementation's value never stands in for one that is missing.
#[test]
fn a_constant_of_other_arguments_is_never_taken() {
    refused(
        "struct W<T> { v: T }
impl W<u32> { const K: u32 = 1; }
fn main() -> u32 { W<u64>::K }",
        "P0203",
        "`W<u64>` has no constant `K`",
    );
}

#[test]
fn a_constant_of_a_generic_implementation_is_for_every_argument() {
    runs(
        "use std::heap::Slot;
#[derive(Literal)]
struct Block<const N: usize> { bytes: Slot<[u8; N]> }
impl<const N: usize> Block<N> {
    pub const UNINIT: Self = Block { bytes: Slot::Uninit };
    pub const PARTS: u32 = 42;
}
fn fresh<const N: usize>() -> Block<N> { Block<N>::UNINIT }
fn main() -> u32 {
    let _small = fresh<16>();
    let _large = Block<64>::UNINIT;
    Block<64>::PARTS
}",
    );
}

#[test]
fn a_constants_initializer_is_checked() {
    refused(
        "struct Page { n: u32 }
impl Page { const SIZE: u32 = true; }
fn main() {}",
        "P0200",
        "expected `u32`, found `bool`",
    );
}

#[test]
fn a_private_constant_is_not_visible_outside_its_module() {
    refused(
        "mod pages {
    pub struct Page { pub n: u32 }
    impl Page { const SIZE: u32 = 1; }
}
use pages::Page;
fn main() -> u32 { Page::SIZE }",
        "P0204",
        "the constant `SIZE` is not visible here",
    );
}

/// A constant of a logical type is one of logical code (`const.logical`),
/// whose value a proof knows.
#[test]
fn a_logical_constant_is_used_by_proofs_and_other_constants() {
    runs(
        "use foundation::corp::AllocId;
use std::mem::INLINE;
struct Pool { len: usize }
impl Pool {
    pub const OWN: AllocId = AllocId::of<Pool>();
    pub const SAME: AllocId = INLINE;
}
const MINE: AllocId = Pool::OWN;
fn stated() needs(@(Pool::OWN === AllocId::of<Pool>())) {}
fn main() -> u32 {
    let _own: @(MINE === AllocId::of<Pool>()) = _;
    let _same: @(Pool::SAME === INLINE) = _;
    stated();
    42
}",
    );
}
