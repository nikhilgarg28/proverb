# Use a proof field as the argument to a generic lemma

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #974 (094952760)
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

### 2026-12-29, separating projection from inference

The [reference test](https://github.com/nikhilgarg28/proverb/pull/974)
checks the explicit application in two contexts on `6537054ed`. In a
`logic fn`, pass `p: Snap<Pair>`. In a runtime function, borrow
`p: &Pair`. In both cases `exact<Nat>(p.same)` proves the equality about
`p` and using the evidence from a second pair fails. Both abbreviated
forms still give P0300.

The initial example above has another problem. A runtime pair in logic
denotes its model. Its [structural model](../spec/02-types.md) leaves
out proof fields. The snapshot keeps them. Use the two explicit callers
as the controls for inference. Changing a model to include its proofs
would alter the existing rule.

### 2026-12-29, PR #974

The [independent client](../compiler/crates/driver/tests/proof_client.prvb)
uses `exact(p.same)` with a snapshot in logic and a shared borrow in
runtime code. It relies on the selected field and its declared type.
The [test](../compiler/crates/driver/tests/proof_arguments.rs) hides that
field and changes the receiver in each caller. All three edits fail.
The structural model continues to omit evidence.
