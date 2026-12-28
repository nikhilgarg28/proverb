# Infer a type when both equality operands are projections

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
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

### 2026-12-28, PR #973

The type checker saves the type of each logical field selection in the
current function. A stated proof such as `h: @(p.x == p.y)` uses the
saved type when choosing the implementation for `exact(h)`. No field
selection or proof search is repeated. Both concrete and generic pairs
check. Swapping the fields or requesting equality on another receiver
gives P0312. A generic type with only `Equiv` still gives P0225.

The regression is
`infer_logic_arguments_from_both_fields_of_a_stated_equality` in
`compiler/crates/driver/tests/build_commands.rs`. Passing a proof field
directly remains [a separate task](proof-inference-proof-fields.md).
