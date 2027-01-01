# RFC 0229 accepted: a type is followed to its value as in Rust, with `*x`, a dot through any number of types, and following at arguments

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:42Z
- **Rules or area:** `ops.deref.star`, `ops.deref.written`, `ops.deref.auto`, `ops.deref.coerce`, `ops.deref.operand`, `ops.deref.limit`, `ops.deref.trait.shows`
- **Source:** Nikhil, in the project's thread on the language audit: "Yes I do, start the impl", when asked "Do you accept RFC 0227 and RFC 0229, including those changes to the existing test programs, so that I can start step 1?". The change to the existing test programs: about 1,900 decided programs in `litmus/` and `litmus-packages/` may be rewritten to the new syntax. Their outcomes stay, except for those that the two RFCs list, where some refused programs are accepted, as in Rust
- **Serves:** differing from Rust only where that is a clear gain
- **Recorded in:** RFC 0229, issues/deref-as-in-rust.md
- **Audit:** Builds on [deref-as-in-rust](deref-as-in-rust.md). Replaces [RFC 0148](rfc-0148-accepted.md) where the two differ
