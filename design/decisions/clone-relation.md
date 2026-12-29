# Clone returns a relation proof with a guarded snapshot law

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `gen.std.clone.copy`, `gen.trait.condition`, `logic.unfold.defaults`
- **Source:** Owner in the Borrow thread, “Yes default body of "true" works better. Let's do that and start using this formulation.” On inherited opacity, “Keep the true default and repeat the trivial body where needed until RFC 0063 lands”.
- **Serves:** —
- **Recorded in:** [RFC 0177](../rfcs/0177-clone-copy-snapshots.md) and [the inherited predicate decision](../../issues/clone-inherited-predicate.md)
- **Audit:** Implements [the chosen guarantee](clone-preserves-copy-snapshots.md) through [method conditions](guarded-methods.md). Keep unconditional model identity. The relation defaults to true. The proof method takes logical snapshot parameters and requires Copy. No new class predicate, change to opacity or implicit invocation of lemmas.
