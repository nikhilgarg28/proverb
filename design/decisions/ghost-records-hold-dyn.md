# Typed memory's ghost records hold values of any type as Core's logical `Dyn`, a type paired with a logical value of it, one universe above the types it holds (Cantor rules out `Dyn` in their own universe): a record is `Dyn::of<T>(v)`, injective by construction, and a value is read back through a permission that names its type, so no type is ever compared. Memory, ghost records and Corp books are large. Large types are second-class: they are never generic arguments (no `Option<Dyn>`), never stored in memory and never put in std containers, so `foundation` declares the large containers it needs, and the kernel and elaboration infer each type's universe. Universe polymorphism, which would lift the generic-argument limit, may come later. While layout is opaque a record holds the whole value

- **Aliases:** —
- **Date (UTC):** 2026-12-19 02:27Z, universe 02:42Z, large types second-class 04:07Z
- **Rules or area:** `mach.model`, Core logic
- **Source:** project thread "Build the sequential machine model up to Heap" (card)
- **Serves:** —
- **Recorded in:** RFC 0082 step 1c; RFC 0085
- **Audit:** —
- **Superseded by:** [ghost-records-hold-val](ghost-records-hold-val.md)
