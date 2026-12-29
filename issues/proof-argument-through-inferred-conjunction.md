# Keep the written shape of a conjunction through an inferred proof binding

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #974 (1582d2c86, tests in 91a136e22)
- **Blocks:** omitting the final intermediate annotation in the LZ4 decoder
- **Rules:** `logic.call.infer.proposition`, `logic.facts.flow`, `logic.capture`

## Goal

The [returned proof](returned-proof-after-match.md) can be applied in
the successful arm. Its result is a conjunction whose right side is a
quantified copy guarantee containing bounded reads. Keep the source
arity when a second lemma takes that conjunction.

## Reproducer

In the [LZ4 experiment](https://github.com/nikhilgarg28/proverb/blob/codex/crucible/examples/lz4/DIARY.md#how-much-of-the-decoder-proof-can-i-omit),
name the second guarantee of `decode` as `read` and match the result.
In the successful arm replace the typed `all` binding with this one.

```proverb-loose
let all = read(room);
let copy = right(all);
```

Here `right<p: Prop, q: Prop>(h: @(p && q)) -> @q` projects the
second conjunct. The second line fails with P0200. Writing out the
type of `all` succeeds. Without that annotation only the fill pass
knows the proposition. Its Core encoding can include the guard for a
read as a premise. An implication written explicitly by the caller
can have the same shape.

## Done when

Check both versions and keep the extra argument for a source implication
even when its premise equals the left conjunct. Reject the other arm,
a wrong proof and a changed buffer. Use the original call's statement
and captured values. Avoid following a chain of initializers or guessing
from the shape of the lowered implication.

## Log

### 2026-12-29, PR #974

Observed after the named guarantee and the explicit conjunction both
worked in the decoder. Removing the type of `all` was the only change.

### 2026-12-29, PR #974, decoder retest

The declaration records how many written binders precede the conjunction
and how many lead its right side. A named application subtracts just its
own arguments. Each binding stores its remaining count. If a match has
incompatible shapes or an unknown head, leave the type to the author.

The fill pass reads the actual proposition at the captured value. If the
right side takes one extra premise equal to the left, it supplies the
premise from that same proof and builds a checked conjunction. An ordinary
written implication keeps its argument. The call in the byte proof also
needs its index and bounds in scope. Matching the named evidence inside
that closure lets the original four-argument call check.

The decoder checked with both bindings inferred. All eleven block tests
passed with incremental verification. In the two-package test, adding a
premise to the exported statement broke the untouched client. Passing
that proof fixed it. Restoring the declaration and caller in the same
cache worked too. Other controls cover overwriting the result, taking
the other branch, changing the buffer, using the wrong index and
claiming the wrong byte. See
[the driver tests](../compiler/crates/driver/tests/proof_arguments.rs).
