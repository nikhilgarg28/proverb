# RFC 0236: Drop order in a partially binding enum pattern

- **Status:** accepted
- **Issue:** issues/ignored-enum-fields.md
- **Supersedes:** none

## Summary

When a pattern takes an owned enum apart, end the named parts as locals,
then drop the ignored fields in declaration order. This makes the order
observable even when an arm binds only one part. It leaves borrowed
patterns to RFC 0227.

## Motivation

Each guard prints its letter when dropped. Pass guards A, B and C to f.

```proverb
enum F { X(G, G, G), N }
fn f(a: G, b: G, c: G) {
    let x = F::X(a, b, c);
    match x { F::X(_, _b, _) => {}, F::N => {} }
}
```

The compiler previously printed `BCA`. The rule gives `BAC`. In the
two-field example `E::X(a, _)`, the model drops the
ignored field first. [The decision on #1243](https://github.com/nikhilgarg28/proverb/issues/1243#issuecomment-8272920042)
settles which behavior to specify.

## Design

A successful pattern introduces its bindings as usual. When their scope
ends, ordinary local cleanup runs newest first. Then visit the ignored
parts of the consumed value in declaration order, descending into a
partly matched field before visiting its next sibling. A whole ignored
field drops by its own ordinary rule. A field covered by `..` counts as
ignored. A name starting with an underscore still binds.

| Pattern on X(A, B, C) | Cleanup at scope exit |
|---|---|
| `F::X(_, _b, _)` | B, A, C |
| `F::X(a, _, c)` | C, A, B |
| `F::X(a, _, c)` after moving c away | A, B |
| `F::X(a, ..)` | A, B, C |
| `F::X(_, _, _)` when consumed | A, B, C |

For `F::X(P { a, b: _ }, _)` with two outer fields, end a, then
drop the ignored b inside P, then the second outer field. Reordering
the written record fields does not reorder ignored fields.

The same cleanup applies on fallthrough, `return`, `break`, `continue`
and an early exit through `?`. For `if let` and `while let`, the scope
is the successful body, once per successful iteration. For `let … else`
it is the surrounding binding scope. A failed test creates no bindings.
A guard that falls through has not committed the move.

## Rules

| Rule | Examples |
|---|---|
| `values.drop` | `litmus-packages/owned-drop-order/partial.accept.json` |

This is an ordering change with no new rejection. The example is a
design fixture. The build will compare actual traces in both C profiles
and the Lean model, including the two-field example from #1243.

## Interactions

`values.match.move` determines whether the value is taken apart. No new
permission to discard a linear field follows. Each destructor still needs
its permissions at its own call. Core ownership checking alone does not
distinguish two legal sequences of independent drops.

## Alternatives

Registering all fields as locals reverses ignored fields. Dropping ignored
parts immediately can release a resource before a named part that uses it.

## Prior art

In Rust the ignored fields stay in x until its scope ends. I ran this
example with a guard that prints its letter from `Drop`.

```rust
struct G(char);
impl Drop for G { fn drop(&mut self) { print!("{}", self.0); } }
enum F { X(G, G, G) }
fn pattern() {
    let x = F::X(G('A'), G('B'), G('C'));
    match x { F::X(_, _b, _) => {} }
    print!("|");
}
```

Rust printed `B|AC`. The bar marks the statement after the match.
Under this rule all three drops precede it, giving `BAC|`.

[Chapter 3](../../spec/03-values-and-places.md) already orders locals
newest first and fields in declaration order. This rule combines
those rules when one pattern introduces both kinds of cleanup.

## Unresolved questions

None. [Nikhil’s decision](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) accepts this RFC and closes the [decision issue](../../issues/ignored-enum-fields.md).
