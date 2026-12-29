# Infer from facts named by a condition or a gives clause

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #974 (094952760)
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

### 2026-12-29, PR #974

Both reduced clients check. The compiler keys the proof by its resolved
binding and uses the condition in its positive arm or the selected
guarantee in the call signature. The proof still refers to the values
at the time of capture. The [client test](../compiler/crates/driver/tests/proof_arguments.rs)
weakens the library guarantee, assigns to the result and changes the
left operand in the branch. Each fails. A signed comparison checks too.
