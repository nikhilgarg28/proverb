# Proofs know the size and alignment of every type without type parameters, computed from its fields; field order and offsets stay unknown without a `repr` (reverses [D150](default-layout-opaque.md) for size and alignment)

- **Aliases:** —
- **Date (UTC):** 2026-12-23 09:30Z
- **Rules or area:** `mach.value`, `mach.value.size`
- **Source:** project thread "Build machine model, Box and Vec" (2026-12-23 09:12Z, 09:16Z and 09:30Z): equal sizes of two types must be provable for `transmute`, and a struct's size is known at compile time
- **Serves:** —
- **Recorded in:** RFC 0112, spec ch82
- **Audit:** [D150](default-layout-opaque.md)
