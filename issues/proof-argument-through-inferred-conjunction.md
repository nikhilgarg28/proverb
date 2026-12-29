# Keep the written shape of a conjunction through an inferred proof binding

- **Kind:** task
- **Status:** open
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
