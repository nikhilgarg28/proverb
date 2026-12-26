# A program with a struct whose `align` parameter is no power of two is not built

- **Aliases:** —
- **Date (UTC):** 2026-12-24 05:56Z
- **Rules or area:** `layout.repr.align`
- **Source:** project thread "Design repr and transmute" (2026-12-24 05:56Z): a silently dropped alignment is easy to miss, and a type over the size limit is refused in the same way
- **Serves:** —
- **Recorded in:** RFC 0111, spec ch111
- **Audit:** —
