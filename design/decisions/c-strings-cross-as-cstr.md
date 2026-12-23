# Text that ends in a zero byte crosses to and from C as `&CStr`, a library type, one `const char *`

- **Aliases:** —
- **Date (UTC):** 2026-12-23 18:48Z
- **Rules or area:** ch11 trust and C, ch15 `text.lit.c`, `foreign.borrow.text`
- **Source:** project thread "Migrate large C++ codebases gradually" (card, choice I11 of RFC 0115)
- **Serves:** —
- **Recorded in:** RFC 0115 (proposed), issue `foreign-boundary`
- **Audit:** —
