# Use a proof field as the argument to a generic lemma

- **Kind:** task
- **Status:** open
- **Blocks:** passing stored evidence without unpacking a structure
- **Rules:** `logic.call.infer.proposition`, `logic.call.infer`

```proverb-loose
use std::logical::exact;
struct Pair { x: Nat, y: Nat, same: @(x == y) }
logic fn by_field(p: Pair) -> @(p.x === p.y) {
    exact(p.same)
}
```

This reports P0300 for a missing implementation. With `exact<Nat>(p.same)`
it gets further and reports P0300 for an unsupported field in logic.
The latter is a separate obstacle to checking this case end to end.
A named proof of the same equality with `exact<Nat>(h)` checks.

## Done when

Check the explicit case as well as the inferred one. Read the field's
declared proposition with its receiver substituted, resolve the bound
and elaborate the field access. Test two distinct receivers so that
`p.same` cannot establish an equality about an unrelated `q`. Preserve
field visibility. Coordinate with the
[projection inference task](proof-inference-projected-terms.md).

## Log

### 2026-12-28, slice lemma experiments

Reproduced with `proverb check` on `6537054ed` while testing the
[proof argument inference proposal](../design/rfcs/0088-proof-argument-inference.md).
