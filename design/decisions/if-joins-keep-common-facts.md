# Only common facts survive an if join

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `elab.join`, `logic.facts.exits`, `ops.block.label`
- **Source:** [Owner decision on PR #1004](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8202626637)
- **Serves:** P1
- **Recorded in:** spec, litmus
- **Audit:** removes the former `elab.join.value` rule and closes the [conditional join facts question](../../issues/conditional-join-facts.md)

After an `if`, only facts known on every arriving path survive. A
snapshot taken at the join does not gain an equality to a conditional
expression of the arrivals' snapshots. Each branch can return both the
value and its proof when the continuation needs such an equality.

This applies the earlier decision that [only facts shared by every
arriving path survive](facts-every-exit-has-are-known-after.md).
