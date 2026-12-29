# Accept an erased call that discards a proof before repeating the call with the same shared permission

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `perm.deed`, `fn.contract.return`, `ops.statement.result`, `ops.statement.value`, `fn.erase`
- **Source:** The owner's answer in the Lean grounding thread for PR #933.
- **Serves:** —
- **Recorded in:** [accepting relay](../../litmus/perm-deed/deed-calls-logical-results-variant-2.accept.prvb), [decision issue](../../issues/charter-discarded-proof.md)
- **Audit:** The proof is an allowed statement under [RFC 0146](../rfcs/0146-a-statement-ignores-no-value.md). The compiler limitation is a [separate task](../../issues/charter-proof-translation.md). The rule and the rejection of linear results are unchanged.
