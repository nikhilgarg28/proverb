# Spare values, small tags and the order of fields (RFC 0212, accepted)

2026-12-30

- An enum without a `repr` stores no tag where its largest variant has values to spare (`layout.enum.spare`), so `Option<bool>` takes
  1 byte and `Option<NonZero<u32>>` takes 4. RFC 0112 allowed that for a single pointer only, and RFC 0111 said that an `Option` keeps its tag.
- A tag has 1 byte, and more only for more than 256 variants or where it costs nothing (`layout.enum`). It had 4.
- A struct can declare spare values with `#[spare(..)]`, and the compiler proves them (`layout.spare.declare`).
- Fields without a fixed layout stand in the order that takes least space, as in Rust (`layout.order`).
