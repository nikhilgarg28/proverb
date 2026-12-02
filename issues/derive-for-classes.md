# Classes written as `#[derive(..)]`

- **Kind:** design
- **Status:** open
- **Rules:** `types.class.syntax`, `types.class.copy`, `types.class.discard`, `types.class.logical`, `gen.derive`, `gen.derive.shape`

## Scope

A class is declared after a colon today: `struct P: Copy { .. }`
(`types.class.syntax`). The owner has decided to drop that form and write
classes as Rust does, `#[derive(Copy)] struct P { .. }`. Underneath, the
implementation still follows from the type's structural shape
(`gen.derive.shape`); only the spelling changes.

The work is an RFC with the rules and examples, and then the change to
the specification, the standard library, the examples and the parser.

## Questions it must answer

1. How is each class written? `Copy` reads as a derive. `!Discard` is the
   absence of a class and `Logical` is not an interface with members; each
   needs a spelling that the derive form can carry, or another form.
2. Is a class then an interface that is derived through the shape like any
   other, or does the compiler still know the classes by name?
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
