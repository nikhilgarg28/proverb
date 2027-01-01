# Follow a type to its value as Rust does: `*x`, a dot through any number of types, following at an argument, and arithmetic on references to numbers

- **Aliases:** —
- **Date (UTC):** 2026-12-31 19:17Z, and 2027-01-01 00:10Z for arguments and arithmetic
- **Rules or area:** `ops.deref.written`, `ops.deref.auto`, `ops.deref.coerce`, `ops.deref.operand`, `ops.deref.trait.shows`
- **Source:** Nikhil, in the project's thread on the language audit: "we should move over to rust syntax for pointer dereference and broader deref trait - so it reads more like rust. No point in keeping separate spelling", and "All look good" to following at an argument (`width(&b)` for a box) and to `r + 1` for an `r: &u32`
- **Serves:** —
- **Recorded in:** RFC 0229 (proposed; its acceptance is a separate decision), issue deref-as-in-rust
- **Audit:** reverses [deref-as-in-zig](deref-as-in-zig.md). RFC 0148 binds until RFC 0229 is accepted
