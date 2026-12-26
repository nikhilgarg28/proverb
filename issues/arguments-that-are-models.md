# Three compiler bugs with models and snapshots as type arguments

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `gen.impl.coherence`, `core.check.destruct`

Found in the review of RFC 0166. Each program is refused, with a wrong error. None is
accepted that should not be.

**Two implementations for `Snap<usize>` and `Snap<u64>`.** On a 64-bit target the type
checker counts these as one type, so there may be only one implementation. The program gets
P0907, a compiler bug, instead of the error for two implementations of one type:

```proverb-loose
trait Says: Logical { logic fn says() -> Nat; }
impl Says for Snap<usize> { logic fn says() -> Nat { 5 } }
impl Says for Snap<u64>   { logic fn says() -> Nat { 7 } }
```

The same pair is accepted for a type's own functions. With `impl Right<Snap<usize>>` and
`impl Right<Snap<u64>>`, a `Right<Snap<u64>>` has the functions of both on this target. On a
32-bit target it has those of one. A warning or an error there would tell the author.

**Taking a type apart.** `let Right { .. } = self` gets P0907 ("not a struct") inside
`impl Right<ModelOf<Wrap<usize>>>`.

**An argument without a trait bound.** For `struct Right<A: Logical + Copy> { .. }`, the type
`Right<ModelOf<Wrap<u64>>>` gets P0225 ("this type's own requirements are not satisfied")
as the argument of another type or function, such as `Slot`. With any trait bound on `A` it
works.

## Log

### 2026-12-26, found
By the review of [RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md), run on the compiler of
that day.
