# Keep `coerce_ref` reversible and use a directional view when a projection forgets logical data

- **Aliases:** —
- **Date (UTC):** 2026-12-30
- **Rules or area:** `coerce.match`, `coerce.value`, `reprchange.borrow`, `reprchange.shared`
- **Source:** the owner in the project thread on PR #994, 2026-12-30, "let's keep coerce_ref reversible and use a directional view for that case"
- **Serves:** —
- **Recorded in:** PR #994, issues/proof-directed-reinterpretation.md
- **Audit:** Consistent with [coerce apart from transmute](coerce-apart-from-transmute.md) and [RFC 0111](rfc-0111-accepted.md). This decides the slice projection question only.
