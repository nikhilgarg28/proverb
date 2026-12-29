# Gaps found while building RFC 0049

- **Kind:** task
- **Status:** open
- **Rules:** `gen.trait.contract`, `core.check.trait`

## Question

These came up in std's `drop` for `Vec` and `Box`. Each has a way around it, and
none belongs to RFC 0049. Which are worth fixing?

- **A trigger's variable that is only in a proof argument.** Proof search counts
  the variable as covered by the trigger, but matching never binds it, so the
  fact is never used.
- **`final!` in the binding gives of `index_mut`** fails with "a name bound
  outside this declaration".
- **A value of a borrowed result, read in the result's own proofs,** gives
  P0907 in place of a message about the contract.
- **A tuple pattern on a `Snap<(A, B)>`** isn't accepted. Naming the parts by
  `.0` and `.1` works.
- **`a === b` for two values of one struct** isn't proved from their equal
  fields unless both are matched first.
- **`Needs` and `Gives` without `Self::`** aren't in scope in an `impl mod` that
  restates a trait implementation of its `spec mod`.
- **A function of an implementation is named `impl#..::f`** in some messages.
- **`#[derive(Fungible)]`** doesn't look inside a field that is a tuple.
- **An edit to a type in a program that writes `#[derive(Drop)]` itself**
  checks the whole program again in a live session, since what a derived
  `drop` needs follows from the `drop` of every type in it. Only the derived
  implementations that lead to the edited type have to be worked out again.
- **`<u32 as Model>::model(x)`** is refused with "`u32` does not implement
  `Model`", and the same on a plain struct or on `[T]`, although every type
  has a model. On a type parameter it works.

## Log

### 2026-12-26, build of RFC 0049

Written down from the build of std's containers.
