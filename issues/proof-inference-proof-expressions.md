# Read the stated proposition of a block or prove! argument

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #974 (4aed34051)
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

### 2026-12-29, PR #974

The type checker follows a block's final expression. It reads a named
proof, the written claim of `prove!` or the annotation on a local proof
binding. An annotated local needs an extra lookup because the caller
chooses its type arguments before checking the body of the block.
The lookup uses the resolved declaration and never reads its initializer.

The [driver test](../compiler/crates/driver/tests/proof_arguments.rs)
checks the original examples and an annotated local. Weakening the premise
fails with P0312. Giving the wrong proof or ending the block with a
semicolon fails with P0200. Using a shadowed local to fix a parameter,
or asking `prove!(_) by h` to supply one, fails with P0281. The test
checks the original file again in the same cache after the five edits.
