# Test both inference with a spare share and an explicit request for its asset

- **Aliases:** —
- **Date (UTC):** 2026-12-28
- **Rules or area:** `perm.charter`, `fn.contract`, `fn.contract.determined`
- **Source:** The owner in the Lean grounding thread for PR #933 asked for both examples.
- **Serves:** —
- **Recorded in:** [spare share accepted](../../litmus/perm-charter/inherent-charter-spare.accept.prvb), [explicit mismatch rejected](../../litmus/perm-charter/inherent-charter-contract-variant-3.reject.prvb), [example review](../../issues/charter-spare-verdict.md)
- **Audit:** The same written borrow determines the same indices after a second creation. Asking explicitly for the other asset disagrees with the written borrow. The [determination rule](../../spec/18-proposed-fungible-contracts.md) and [permission example decision](permission-programs-rewritten-in-rfc-0080.md) still apply. Only the examples change.
