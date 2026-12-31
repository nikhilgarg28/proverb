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
file ends in `.prvb`. The Rust printed from `x.prvb` is `x.rs`, whose first line says
so and holds a hash of the rest. Any other `x.rs` beside `x.prvb` is an error, an
edited one included, and is never overwritten. The crate's root is Rust.

r[mixed.package]
A package with a mixed crate is described by `Cargo.toml` alone. Cargo decides its
dependencies, versions, features and targets, and the rules of
[chapter 17](17-packages.md) don't apply to it. A `Proverb.toml` in the same
directory is an error.

r[mixed.dependency]
An item of another mixed crate is a Rust item: a Proverb module that names it sees
its Rust interface, without the contracts of its source.

## Names

r[mixed.names]
In a mixed crate, `use` and paths name Rust items as they name Proverb ones:
`crate::`, `self::` and `super::` lead to modules of either language, and a
dependency in `Cargo.toml` is named as in Rust. Rust's rules say which Rust items
a Proverb module can name. This is an exception to
[mod.import](115-proposed-foreign-boundary.md).

r[mixed.std]
`rust_std` names Rust's `std`. `std` stays Proverb's. Of Proverb's `std`, a mixed
crate can use what exists only in proofs, `Option`, `Result`, references, `abort`,
`assert`, and the methods of integers, floats, `bool`, `char`, `str`, arrays and
slices. Any other type or function of it is refused, and the error names its
counterpart in `rust_std` if there is one.

## Types

r[mixed.types]
A struct or enum of one language is the same type in the other, with the fields and
variants that are visible there. Integers, floats, `bool`, `char`, `str`, tuples,
arrays, slices, `Option`, `Result`, and `&T` and `&mut T` parameters are written
the same in both. `impl FnMut(A) -> B` and `impl FnOnce(A) -> B` as the type of a
Rust parameter is `|A| -> B`. A `#[non_exhaustive]` struct or enum of another crate is
matched and built only as Rust allows.

r[mixed.cross]
A type **crosses** if Rust code can be trusted with its values. A Rust type crosses if
its type arguments do, and a type of `mixed.types` or a reference if the types in it
do. A struct or enum of a Proverb module crosses if its type arguments do, unless

- it isn't `Discard`, or reaches a type that isn't;
- it has a logical parameter other than a lifetime;
- it reaches `OneThread`.

A type reaches another as in [types.class.send](134-proposed-threads.md), through its
parts and theirs. A proof or permission in a field is no obstacle by itself.

The type of a proof, a permission or another value that is erased doesn't cross, nor
does a tuple with one in it. A closure or function pointer type crosses if its
parameters, its result and what it captures do, it needs only what `mixed.needs` lets
Rust code give, and it gives nothing.
What Proverb code passes to a Rust function or to a closure from Rust, or stores in a
Rust type, has a type that crosses, and so has each type argument of a Rust item.

r[mixed.unsupported]
A Rust item whose signature has no Proverb form, or that is `unsafe` or `async`,
can't be named in a Proverb module. The error says which part has no form. Such an
item is no error in a crate whose Proverb modules don't name it.

r[mixed.references]
The lifetime parameters of a Rust type are parameters `k: Lifetime`. In a Rust
signature, a reference inside another type is `Ref<k, T>` or `RefMut<k, T>`, for the
lifetime `k` that Rust gives it. A parameter that is itself a reference is `Ref<k, T>`
or `RefMut<k, T>` if its lifetime occurs elsewhere in the signature, and `&T` or
`&mut T` otherwise. As an exception, a result `&T` or `&mut T` that borrows from one
such parameter is written as in Rust, and so is the parameter. A call of a Rust function, or of a
Rust trait's method, needs `&Alive<k>` for each such `k`, and for each lifetime in its
type arguments.

r[mixed.references.drop]
A Proverb module can't have a value of a type if Rust's drop check requires a lifetime
in the type to be live when the value is dropped. So `Vec<Ref<k, T>>` is allowed. A
type whose own destructor may read what it borrowed isn't.

## Traits

r[mixed.bounds]
A Rust trait can bound a type parameter in a Proverb module. A type satisfies the
bound if it crosses and implements the trait in Rust. A type parameter crosses only if
it has such a bound; `rust_std::marker::Sized` is one that asks for nothing more. A
Rust trait has no laws in Proverb. A type implemented in Rust is `Send` in Proverb if it
is `Send` and `Sync` in Rust.

r[mixed.impl]
A Proverb module can implement a Rust trait for a type that crosses, where Rust allows
it. An implementation of a method can leave out `&Abort` and `&Alive<k>`, which
the trait's methods need by `mixed.abort` and `mixed.references`. This is an exception
to [gen.trait.contract](07-generics.md).

r[mixed.traits]
Rust code can't name a trait that a Proverb module declares, nor call its methods.

r[mixed.derive]
`#[rust(derive(..))]` on a struct or enum in a Proverb module puts Rust's
`#[derive(..)]` on the printed type. It takes the traits that Rust's `std` can derive.
On a type that doesn't cross, or has a field that `mixed.hidden` hides, it takes only `Debug`, `Hash`,
`PartialEq`, `Eq`, `PartialOrd` and `Ord`, which make no new value of the type. The
printed type then implements those Rust traits, on Rust's conditions. The attribute is an
error outside a mixed crate.

## What Proverb believes about Rust

r[mixed.claims]
A Rust item is believed to have the types in its signature, and nothing more. A
call of a Rust function gives no fact about its result, and none about what
an `&mut` argument holds afterwards.

r[mixed.abort]
A call of a Rust function, of a method of a Rust trait, or of a closure or
function pointer that Rust code passed needs `&Abort`. Dropping a value doesn't, even if a Rust destructor runs.

## What Rust can do with Proverb

These rules bind the Rust code of the crate and of every crate that depends on it.

r[mixed.needs]
Rust code can name a Proverb function if each type in its signature crosses, and it
needs nothing but `&Abort` and `&Alive<k>` for lifetimes `k` of its signature. Any
other function can't be named by Rust code, whatever its visibility, except by
`mixed.needs.check` and `mixed.needs.unsafe`. A proof that is an ordinary parameter
counts as a need here. A proof in `gives` doesn't count at all, since Rust code can
only ignore it. A permission in `gives` counts as part of the signature.

r[mixed.needs.check]
`#[rust(check)]` lets Rust code call a function whose types cross and whose remaining needs are propositions
that a program can test: comparisons, `&&`, `||` and `!` over integers, `bool` and
`char`, built from its parameters, their visible fields and the lengths of slices with
`+`, `-` and `*`. Each call from Rust tests them first, without overflow, and ends the
program if one is false. Calls from Proverb test nothing. The attribute is an error if
a need has another form.

r[mixed.needs.unsafe]
`#[rust(unsafe)]` on a function whose types cross makes it an `unsafe fn` for Rust
code. Its needs are printed as its safety comment. Proverb code calls it as before.

r[mixed.hidden]
If a Proverb struct or enum that crosses has a field that is erased, or whose type
mentions another field or doesn't cross, then Rust code sees none of its fields or
variants. It can neither read nor write them, nor build the value. Rust code can't
name a Proverb type that doesn't cross.

r[mixed.panic]
If a Rust panic would leave a Proverb function or closure, the program ends there if it

- holds a value whose type isn't `Discard`;
- has an open place, owned, borrowed or captured ([values.open](03-values-and-places.md));
- is inside a `using` block that does more than lend a reference; or
- is the `drop` of a type with a field that isn't `Discard`.

Otherwise the panic unwinds as through a Rust function, and drops what the function
holds. `abort` and a failed `assert` end the program, as
[overview.aborts](01-overview.md) says.

r[mixed.test]
A `#[test]` in a Proverb module is run by `cargo test`. A failed `assert` in a
test build is a Rust panic, with the rule above, so that the harness can report it.
[test.isolation](19-configuration-and-tests.md) doesn't apply.
