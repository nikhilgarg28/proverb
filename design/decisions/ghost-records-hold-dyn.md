# Typed memory's ghost records hold values of any type as Core's logical `Dyn`, a type paired with a logical value of it: a record is `Dyn::of<T>(v)`, `Dyn::of` is proved injective in Lean, and a value is read back through a permission that names its type, so no type is ever compared. While layout is opaque a record holds the whole value

- **Aliases:** —
- **Date (UTC):** 2026-12-19 02:27Z
- **Rules or area:** `mach.model`, Core logic
- **Source:** project thread "Build the sequential machine model up to Heap" (card)
- **Serves:** —
- **Recorded in:** RFC 0082 step 1c
- **Audit:** —
