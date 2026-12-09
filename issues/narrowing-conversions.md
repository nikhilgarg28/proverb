# One rule for narrowing conversions

- **Kind:** design
- **Status:** later
- **Rules:** `types.logical`

## Scope

Where logical code has an `Int` and a `Nat` is expected, the typer now
inserts a call of std's `to_nat` (language item `int.to_nat`). Its proof
`@(0 <= i)` is a hole that elaboration fills by search, and when search
fails the error suggests writing the conversion with a proof. That rule is
hard-coded to this one pair of types.

The design to write replaces it with a general one. A trait `Narrow<T>`
gives the conversion and its condition, and one typer rule inserts it
wherever a value of `Self` meets an expected `T`. It applies to logical code
first. It could also cover `bool` standing for `Prop` (`b === true`), which
is another hard-coded coercion today.

Questions it must answer:

- Is the rule logical-only, or does runtime code narrow too?
- How does inference pick the target when several `Narrow` impls fit?
- How is the condition's proof named, so it can be given explicitly?
- Does `bool` to `Prop` fit the same trait, with a condition that is always
  true?

## Log

### 2026-12-09, PR #135
Raised by the owner when choosing the `Int` to `Nat` coercion: hard-code it
now, and generalize it later.
