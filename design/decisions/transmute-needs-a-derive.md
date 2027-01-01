# A type is transmuted only when its author derives `IntoBytes`, `TryFromBytes` or `FromBytes`, and the compiler checks that the layout allows it

- **Aliases:** —
- **Date (UTC):** 2026-12-23 10:11Z
- **Rules or area:** `bytes.class`, `bytes.class.derive`
- **Source:** project thread "Design repr and transmute" (2026-12-23 10:11Z): a value made from bytes skips the type's constructors, so the author says that it may be
- **Serves:** —
- **Recorded in:** RFC 0111, spec ch111
- **Audit:** —
