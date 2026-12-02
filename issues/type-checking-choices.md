# Choices type checking made where the specification is silent

- **Kind:** decision
- **Status:** open
- **Rules:** `gen.std`, `mod.vis.default`, `values.place`

## Question

Type checking checks the runtime code of each body. Where the
specification does not say, it chose.
[compiler/crates/types/TYPES.md](../compiler/crates/types/TYPES.md) lists
the choices still open. These are the ones most likely to matter:

1. **What `==` and `<` are defined on.** Equality: the primitive types,
   `Ptr`, tuples, `Option` and `Result` whose parts have it, and a type of
   the program that implements `PartialEq` or `Eq`. Ordering: numbers,
   `char`, tuples whose parts have it, and a type that implements
   `PartialOrd` or `Ord`. `gen.std` says `a == b` calls `PartialEq::eq`;
   until the library declares which standard types implement it, this is
   the list.
2. **How visible a method is with no keyword.** As any declaration: its
   file alone (`mod.vis.default`). Name resolution left this open (its
   choice 9, in [resolution-choices](resolution-choices.md)).
3. **A call as a place.** A call is a place when the function returns by
   `&` or `&mut`, so `first_mut(&mut v) = 7` is accepted and `get() = 3`
   is not.

## Options

For each: confirm the choice, or say otherwise and the checker changes
with a test that fails today.

## Accepted method visibility

Choice 2 is settled by N4 in
[resolution-choices](resolution-choices.md): ordinary methods default to
file-private visibility; interface members and their implementations
inherit the interface's visibility without independent modifiers. This
includes default/logical methods and associated types. The implementation
and tests are deferred to completion of the name-binding section. The
other choices remain open.

## Log

### 2026-11-30, type checking

Raised with the type checker, which had to choose.

### 2026-11-30, owner, in conversation on #11

Decided, as Rust has them: a number nothing fixes is an `i32` or an
`f64`; `&`, `|` and `^` are defined on `bool`; `let x;` is part of the
language, assigned before it is read and once unless `mut`. A shift
amount is a `u32`, against Rust's any integer type. The rules are in
#12; the checker follows them in the pull request stacked on #11. The
other three choices remain open.

### 2026-12-01, owner, name-binding review (N4)

Accepted the split between ordinary method visibility and inherited
interface-member visibility after comparing it with Rust. Recorded in
resolution-choices; this closes the method-visibility subquestion only,
not the other type-checking choices or their implementation work.
