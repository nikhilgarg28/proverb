# Restore automatic proof of the frame lemma

- **Kind:** task
- **Status:** open
- **Rules:** `logic.hole`, `logic.level.param`

## Goal

In [keeps_frame](../foundation/corp/corp.prvb), replace the application of
`neither_right` with `_` and remove the helper. This worked before RFC 0159.

The facts in scope are `!p` and `p <==> (q || r)`. The goal is `!r`.
Here `p` is ownership of the join of two stakes, and `q` and `r` are
ownership of each stake at the same location. Search finds the proof for
three abstract propositions in the helper. It should also find it in the
original context where the propositions use `K::Stake`.

## Verification

Check the standard library with the original hole. Add a source test
using the associated type of a generic Corp and check the resulting proof
in Core. A negative case with the fact `!p` removed must still fail.
Keep the existing proof rules and search limits.

## Log

### 2026-12-26, PR #864

The second review identified this difference from main. The helper keeps
the proof checked while the difference in search is investigated.
