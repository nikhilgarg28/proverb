# An enum's tag is fixed with Rust's `repr(u8)` and `repr(C, u8)` and tag values; the two forms with an unclear layout are errors

- **Aliases:** —
- **Date (UTC):** 2026-12-23 16:35Z
- **Rules or area:** `layout.repr`, `layout.repr.tag`
- **Source:** project thread "Design repr and transmute" (2026-12-23 16:35Z): chosen over one form for every enum, and over no `repr` on enums with payloads
- **Serves:** —
- **Recorded in:** RFC 0111, spec ch111
- **Audit:** —
