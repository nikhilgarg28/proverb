# Classes written as `#[derive(..)]`

- **Kind:** design
- **Status:** closed
- **Closed by:** the landing of RFC 0004, which implements it
- **Rules:** `types.class.derive`, `types.class.copy`, `types.class.discard`, `types.class.logical`, `gen.derive`, `gen.derive.shape`

## Scope

A class is declared after a colon today: `struct P: Copy { .. }`
(`types.class.derive`). The owner has decided to drop that form and write
classes as Rust does, `#[derive(Copy)] struct P { .. }`. Underneath, the
implementation still follows from the type's structural shape
(`gen.derive.shape`); only the spelling changes.

The work is an RFC with the rules and examples, and then the change to
the specification, the standard library, the examples and the parser.

## Questions it must answer

1. How is each class written? `Copy` reads as a derive. `!Discard` is the
   absence of a class and `Logical` is not an interface with members; each
   needs a spelling that the derive form can carry, or another form.
2. Which classes does the compiler derive itself? The owner has said that
   it owns the derivation for the marker classes, such as `Logical` and
   `!Discard`. The RFC lists them all and says what the compiler checks
   for each.
3. What happens to `T: ?Discard` on a type parameter, which is a bound and
   not a declaration?
4. Does a class in a `derive` list mix with ordinary derived interfaces, as
   in `#[derive(Copy, PartialEq)]`?
5. Which decided examples and rule texts change?

## Where

[spec/02-types.md](../spec/02-types.md), classes;
[spec/07-generics.md](../spec/07-generics.md), derived interfaces.

## Log

### 2026-12-02, owner's decision

While listing where Proverb's syntax departs from Rust's for constructs
that have a close Rust analog, the owner decided to get rid of
`struct P: Copy { .. }` and use a Rust-like `#[derive(..)]`, noting that
in practice it still goes through the structural shape. An RFC is to
follow.

### 2026-12-02, owner's answers

The compiler owns the derivation for special marker classes such as
`Logical` and `!Discard`; they do not go through a library `derive impl`.
How each is spelled inside `#[derive(..)]` is still for the RFC.

This is to be done in a single RFC with the two renames,
[rename-import-to-use](rename-import-to-use.md) and
[rename-interface-to-trait](rename-interface-to-trait.md).

### 2026-12-02, RFC 0004 accepted

The owner accepted RFC 0004, which covers this. The questions above are
answered there. This stays open until the rewrite and the implementation
land.

### 2026-12-02, landed

Implemented with RFC 0004: the specification, library, examples and
tests use the new spelling, the parser reports the old one (P0017), and
the rule ids are renamed.

### 2026-12-04, `derive impl` retired

RFC 0006 retires the `derive impl` form this issue mentions: a derive macro, made a trait's by `derive X using m;`, does what it did. The parser now reports `derive impl` (P0017) with the derive macro to write; the macro build (`issues/macros-build.md`) has the details. The text above is history and is not rewritten.
