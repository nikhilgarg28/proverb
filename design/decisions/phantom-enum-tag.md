# A runtime enum may derive `Phantom` with at most one variant, all fields Phantom and no explicit representation, and it has no tag

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `types.class.phantom`, `types.enum`, `mach.value.size`
- **Source:** The owner's answer in the Lean grounding thread for PR #933.
- **Serves:** —
- **Recorded in:** [RFC 0186](../rfcs/0186-phantom-enums.md), [decision issue](../../issues/phantom-enum-tag.md)
- **Audit:** Confirms the enum portion of [D127](permission-seal-covers-module-tree.md) and states its representation condition. Logical enums are unchanged.
