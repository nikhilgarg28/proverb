# Keeping an outer sibling when a nested field has a dependent sibling

- **Kind:** decision
- **Status:** open
- **Blocks:** listing nested updates and preserving unrelated facts at a join
- **Rules:** `elab.join`, `core.check.join`, `core.check.loop`, `logic.version`, `core.check.call.part`

## Question

Take a whole record `p` with independent fields `inner` and `y`. Inside
`inner`, the type of `data` mentions `count`. On one branch open and
restore `inner` with a new count and corresponding data. Assume the
dependent record is well formed again at both jumps. Neither branch
touches `p.y`. Consider a proof about `p.y` from before the branch.

- [Chapter 13](../spec/13-core.md#checking-statements) excludes
  `p.inner.count` from the signature and names the struct at that level.
  Listing `p.inner` would leave `p.y` unchanged.
- [Chapter 14](../spec/14-elaboration.md) and the
  [accepted design](../design/rfcs/0125-joins-list-written-fields.md)
  say to list the whole local when a sibling depends on a field along
  the written path. Listing `p` gives a fresh projection for `p.y`.
- [Versioning](../spec/05-logic.md) preserves knowledge about fields
  that were not written. Both paths here still know the old fact.

Does opening the nested struct already count as a write of `p.inner`
when forming the write list? If so the dependent step has disappeared
before the listing rule runs. Otherwise the choice of root affects how
the unchanged projection is justified.

## Options

1. Record the write at the enclosing struct that must be opened. For
   multiple dependent steps, move up far enough to list a legal field.
   In the example the signature lists `p.inner`.
2. Keep the whole local rule and specify how jumps preserve the projection,
   for instance by passing an equality about `p.y` on every incoming
   path. Forgetting that field without justification would conflict with
   the stated preservation of unwritten fields.

## Log

### 2026-12-29, PRs #933 and #951

[JoinTargetCases](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/JoinTargetCases.lean)
compares the two permitted binder shapes and the corresponding symbolic
observations. It isolates the input to the listing step. It does not
establish that an admitted source program necessarily loses a fact.
