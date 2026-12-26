# `&A` can be viewed as `&B` and `&mut A` as `&mut B` without a copy, when the alignment of the types allows it

- **Aliases:** —
- **Date (UTC):** 2026-12-23 16:42Z
- **Rules or area:** `transmute.view`, `transmute.view.mut`, `transmute.view.try`
- **Source:** project thread "Design repr and transmute" (2026-12-23 16:42Z): chosen over `&` only, and over a later RFC
- **Serves:** —
- **Recorded in:** RFC 0111, spec ch111
- **Audit:** —
