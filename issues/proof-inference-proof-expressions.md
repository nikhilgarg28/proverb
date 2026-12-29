# Read the stated proposition of a block or prove! argument

- **Kind:** task
- **Status:** open
- **Blocks:** composing an inline proof with a generic lemma
- **Rules:** `logic.call.infer.proposition`, `logic.call.infer`

```proverb-loose
use std::logical::exact;
logic fn use_it(x: Nat, y: Nat, h: @(x == y)) -> @(x === y) {
    exact({ h })
}
```

`exact(h)` checks. The block reports P0300 for a missing implementation.
Replacing the argument by `prove!(x == y)` or `prove!(x == y) by h`
also fails. All three forms check with `exact<Nat, x, y>`.

## Done when

Use the block's final expression or the explicitly written claim to
select the implementation. Confirm the proof body still has to establish
the claim. A term bound only inside the block must never escape, and
`_` cannot be used to choose the missing parameters by proof search.

## Log

### 2026-12-28, slice lemma experiments

Reproduced with `proverb check` on `6537054ed` while testing the
[proof argument inference proposal](../design/rfcs/0088-proof-argument-inference.md).
