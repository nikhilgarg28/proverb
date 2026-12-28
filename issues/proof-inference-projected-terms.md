# Infer a type when both equality operands are projections

- **Kind:** task
- **Status:** open
- **Blocks:** using generic equality lemmas on fields of a logical value
- **Rules:** `logic.call.infer.proposition`, `logic.call.infer`

```proverb-loose
use std::logical::exact;
struct Pair { x: Nat, y: Nat }
logic fn use_it(p: Pair, h: @(p.x == p.y)) -> @(p.x === p.y) {
    exact(h)
}
```

P0300 reports a missing implementation. `exact<Nat>(h)` checks.
If the right operand is instead a named `y: Nat`, inference works from
that name. This example already has a named proof with an explicit type.
Neither operand by itself names a local variable.

## Done when

Recover the operand type from the projections in the stated proposition
in time to check the bound. Confirm that swapping the fields in the
requested result does not silently change the inferred arguments. Keep
ordinary type and trait checks. This is independent of
[passing a proof field](proof-inference-proof-fields.md).

## Log

### 2026-12-28, slice lemma experiments

Reproduced with `proverb check` on `6537054ed` while testing the
[proof argument inference proposal](../design/rfcs/0088-proof-argument-inference.md).
