# Check guarded methods through generic wrappers in Core

- **Kind:** task
- **Status:** open
- **Blocks:** Clone for Option, tuples and arrays under the Copy exactness law
- **Rules:** `gen.trait.condition`, `gen.trait.omission`

## Goal

Check the same reason for a legal omission in the front end, Core and
Lean. In this example the only implementation of B needs X to implement A.

```proverb
trait A {}
trait B {}
struct X {}
struct W<T> { x: T }
impl<T: A> B for W<T> {}
trait Base { fn code(&self) -> u32 where Self: B; }
impl Base for W<X> {}
```

Check the program end to end. Adding an implementation of A for X must
then require code. Cover conflicting conditions, tuple heads and Logical.
Treat an unresolved associated field as possibly Copy, even in a wrapper.

## Verification

For a Copy-derived W with a single T field, verify that a method with
`where Self: Copy` can use a method that needs `T: Copy`. Check the proof
in the implementation witness as well as the method body. A phantom
argument or an associated field need not imply that its parameter is Copy.
Keep the requirement that implementations repeat the trait's conditions.
Exercise ordinary methods on W and borrowed slice laws whose conditions
mention only a constructed type. Reject a call without evidence.

Check a Clone implementation for W under both `T: Clone` and
`T: Clone + Copy`. Require the exact snapshot postcondition in the Copy
case. Reject a body that changes a field omitted from the model.

## Log

### 2026-12-29, reviews of PRs #926 and #979

The omission checker can discharge conditions that Core rejects with
P0907. A guarded method on W can also lose the Copy evidence for T
(P0225). The explicit Clone plus Copy case reaches a separate witness
interface mismatch (P0907). The existing guarded-method tests that end
after type checking do not exercise these paths.
