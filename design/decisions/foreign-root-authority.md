# A foreign caller must hold the listed authority and the trusted boundary grants a fresh root by value on each invocation

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `fn.entry.roots`, `trust.abi.definition`, `trust.abi.callback`, `trusted.roots`, `assumed.foreign-callers`
- **Source:** The owner's answer in the Lean grounding thread for PR #933.
- **Serves:** —
- **Recorded in:** [RFC 0187](../rfcs/0187-foreign-entry-roots.md), [by value](../../litmus-packages/fn-entry/extern-takes-root.accept.json), [borrowed](../../litmus-packages/fn-entry/extern-borrows-root.reject.json), [decision issue](../../issues/foreign-entry-root-grant.md)
- **Audit:** Refines the grant in RFC 0134 and retains the caller assumption of RFC 0003. The [main entry syntax](needs-gives-differences-settled.md) and ordinary calls from checked code are unchanged.
