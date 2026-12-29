# Infer from facts named by a condition or a gives clause

- **Kind:** task
- **Status:** open
- **Blocks:** using a fact directly after a branch or runtime call
- **Rules:** `logic.call.infer.proposition`, `logic.call.infer`

```proverb-loose
use std::logical::exact;
fn give(x: u32) -> (r: u32) gives(@(x == r)) { x }
fn after_call(x: u32) {
    let y # (h) = give(x);
    let _r: @(x === y) = exact(h);
}
fn in_branch(x: u32, y: u32) {
    if h: x == y {
        let _r: @(x === y) = exact(h);
    }
}
```

Each function independently reports P0300 for a missing implementation.
Both check with `exact<Nat>(h)`. The fact has a name and a stated
proposition even though neither binding has a handwritten proof type.

## Done when

Check both cases with inferred arguments. Use the condition or the
instantiated guarantee, including the returned name and captured values
at the call. Test that reassigning a runtime variable does not transfer
the old fact to the new value. Do not search for unrelated facts.

## Log

### 2026-12-28, slice lemma experiments

Reproduced with `proverb check` on `6537054ed` while testing the
[proof argument inference proposal](../design/rfcs/0088-proof-argument-inference.md).
