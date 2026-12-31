# 226. Proposed: crates of Rust and Proverb modules (RFC 0226)

**Every rule in this chapter is proposed by
[RFC 0226](../design/rfcs/0226-mixed-crates.md), a draft. None binds until the
owner accepts it.** The questions still open are on
[mixed-crates](../issues/mixed-crates.md).

A **mixed crate** is a Rust crate, built by cargo, with at least one module
written in Proverb. A **Rust item** is an item written in Rust: in the crate, in
one of its dependencies or in Rust's `std`. **Rust code sees** a Proverb item if
Rust's own rules let some Rust code name it.

The Proverb modules are checked, then printed as Rust without `unsafe` blocks, and rustc
compiles the whole crate.

## The crate

r[mixed.module]
A module of a mixed crate is a Proverb module if a `mod` line names it and its
file ends in `.prvb`. The module has one source: a `.prvb` file together with a
`.rs` file for the same module is an error, unless the `.rs` file is the one
printed from it. The crate's root is Rust.

r[mixed.package]
A package with a mixed crate is described by `Cargo.toml` alone. Cargo decides its
dependencies, versions, features and targets, and the rules of
[chapter 17](17-packages.md) don't apply to it. A `Proverb.toml` in the same
directory is an error.

## Names

r[mixed.names]
In a mixed crate, `use` and paths name Rust items as they name Proverb ones:
`crate::`, `self::` and `super::` lead to modules of either language, and a
dependency in `Cargo.toml` is named as in Rust. Rust's rules say which Rust items
a Proverb module can name. This is an exception to
[mod.import](115-proposed-foreign-boundary.md).

r[mixed.std]
`rust_std` names Rust's `std`. `std` stays Proverb's. Of Proverb's `std`, a mixed
crate can use what exists only in proofs, `Option`, `Result`, and references. Any
other type or function of it is refused, and the error names its counterpart in
`rust_std` if there is one.

## Types

r[mixed.types]
A struct or enum of one language is the same type in the other, with the fields and
variants that are visible there. Integers, floats, `bool`, `char`, `str`, tuples,
arrays, slices, `Option`, `Result`, and `&T` and `&mut T` parameters are written
the same in both. `impl FnMut(A) -> B` and `impl FnOnce(A) -> B` as the type of a
Rust parameter is `|A| -> B`. A `match` on a `#[non_exhaustive]` enum of another
crate needs a wildcard arm.

r[mixed.unsupported]
A Rust item whose signature has no Proverb form, or that is `unsafe` or `async`,
can't be named in a Proverb module. The error says which part has no form. Such an
item is no error in a crate whose Proverb modules don't name it.

r[mixed.references]
A reference in a Rust signature that isn't the outer type of a parameter is
`Ref<k, T>` or `RefMut<k, T>`, with `k: Lifetime` where Rust has a lifetime. The
lifetime parameters of a Rust type are parameters `k: Lifetime`. A Rust function
with such lifetimes needs `&Alive<k>` for each.

r[mixed.references.drop]
A Rust type that has a lifetime parameter and a destructor can't be named in a
Proverb module.

## Traits

r[mixed.bounds]
A Rust trait can bound a type parameter in a Proverb module. A type satisfies the
bound exactly if it does in Rust. A Rust trait has no laws in Proverb.

r[mixed.impl]
A Proverb module can implement a Rust trait for a type that it declares, where Rust
allows it. A method may need only what `mixed.needs` lets Rust code give.

r[mixed.traits]
Rust code can't name a trait that a Proverb module declares.

r[mixed.derive]
`#[rust(derive(..))]` on a struct or enum in a Proverb module puts Rust's
`#[derive(..)]` on the printed type. The type then implements those Rust traits, on
Rust's conditions. The attribute is an error outside a mixed crate.

## What Proverb believes about Rust

r[mixed.claims]
A Rust item is believed to have the types in its signature, and nothing more. A
call of a Rust function gives no fact about its result, and none about what
an `&mut` argument holds afterwards.

r[mixed.abort]
A call of a Rust function needs `&Abort`. So does a call of a method of a Rust
trait.

## What Rust can do with Proverb

r[mixed.needs]
Rust code can give a Proverb function `&Abort`, and `&Alive<k>` for a lifetime `k`
of its signature. A function that needs anything else can't be named by Rust code,
whatever its visibility, except by `mixed.needs.check` and `mixed.needs.unsafe`.

r[mixed.needs.check]
`#[rust(check)]` on a function whose other needs are all decidable propositions
about its parameters lets Rust code call it. Each call from Rust tests them first
and ends the program if one is false. Calls from Proverb test nothing. The
attribute is an error if one of them isn't decidable.

r[mixed.needs.unsafe]
`#[rust(unsafe)]` on a function makes it an `unsafe fn` for Rust code. Its needs
are printed as its safety comment.

r[mixed.invariant]
Rust code sees no field of a Proverb struct or variant that has a field holding a
proof. It can neither read nor write the others, nor build the value.

r[mixed.invariant.index]
Rust code can't name a Proverb type that has a logical parameter other than a
lifetime, nor an item whose signature has one.

r[mixed.linear]
A value whose type isn't `Discard` can't be passed to a Rust function, by value or
by `&mut`, stored in a Rust type or returned to Rust code. Rust code can't name an
item whose signature takes or gives one by value or by `&mut`.

r[mixed.panic]
If a Rust panic would leave a function that holds a value whose type isn't
`Discard`, the program ends there. Otherwise it unwinds through Proverb functions
as through Rust ones, and drops what they hold. `abort` and a failed `assert` still
end the program, as [overview.aborts](01-overview.md) says, except that a failed
`assert` in a test fails that test only.
