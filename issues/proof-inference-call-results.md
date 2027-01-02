# Use the stated result of a proof call before selecting implementations

- **Kind:** task
- **Status:** open
- **Blocks:** passing the result of one lemma directly to another with trait bounds
- **Rules:** `logic.call.infer.proposition`, `logic.call.infer`

```proverb-loose
use std::logical::exact;
logic fn give(x: Nat, y: Nat, h: @(x == y)) -> @(x == y) { h }
logic fn use_it(x: Nat, y: Nat, h: @(x == y)) -> @(x === y) {
    exact(give(x, y, h))
}
```

P0300 says the implementation cannot be found. The same call checks
with `exact<Nat, x, y>`. So does binding the result to
`let p: @(x == y) = give(x, y, h);` and calling `exact(p)`.
An unannotated `let p = give(x, y, h);` still fails, as does a plain
`let p = h;` followed by `exact(p)`.

## Done when

Instantiate the inner signature at its actual arguments before resolving
the outer bound. Test distinct caller names, a swapped argument order
and a wrong final equality. Use no expected result, body unfolding or
proof search. Keep the unannotated local as a separate control. RFC 0088
explicitly covers the call and typed locals, and does not specify
general propagation through inferred locals.

## Log

### 2026-12-28, slice lemma experiments

Reproduced with `proverb check` on `6537054ed` while testing the
[proof argument inference proposal](../design/rfcs/0088-proof-argument-inference.md).
