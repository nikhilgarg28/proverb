# A value or a borrow becomes one of a `repr(transparent)` struct around it wherever the struct could be written, with no derive

- **Aliases:** —
- **Date (UTC):** 2026-12-26 08:59Z
- **Rules or area:** `coerce.match`
- **Source:** project thread "Design repr and transmute" (2026-12-26 08:59Z): chosen over a derive, which would let every module wrap, and over a later RFC
- **Serves:** —
- **Recorded in:** RFC 0111, spec ch111
- **Audit:** —
