# RFC 0187 is accepted: a value may change type when a proof says its bytes represent the target

- **Aliases:** —
- **Date (UTC):** 2026-12-31 16:32Z
- **Rules or area:** `reprchange.image`, `reprchange.parts`, `reprchange.authority`, `reprchange.borrow`, `reprchange.shared`, `reprchange.write`, `reprchange.derived`, `reprchange.owner`
- **Source:** Nikhil, choosing "Accept it" on the card "Accept RFC 0187, changing a value's type with a proof (reinterpret)?" in the thread "Design repr and transmute"
- **Serves:** —
- **Recorded in:** RFC 0187, spec ch187
- **Audit:** Adds an explicit route beside the byte classes of [the derive decision](transmute-needs-a-derive.md). Keeps [`coerce` apart from `transmute`](coerce-apart-from-transmute.md) and [the reversible `coerce_ref`](coerce-ref-stays-reversible.md)
