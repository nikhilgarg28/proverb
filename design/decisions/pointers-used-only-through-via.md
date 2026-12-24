# A pointer is used only through the built-in `p.via(&g)`/`p.via_mut(&mut g)`; no `*` on `Ptr`

- **Aliases:** D158
- **Date (UTC):** 2026-12-18 06:03Z-06:06Z
- **Rules or area:** `ptr.borrow`
- **Source:** project thread "Brainstorm storage protocols for the resource algebra"
- **Serves:** —
- **Recorded in:** RFC 0082 (PR #261)
- **Audit:** —
- **Superseded by:** [Access through claims](memory-access-goes-through-claims.md) (the spelling; `*` on `Ptr` stays rejected)
