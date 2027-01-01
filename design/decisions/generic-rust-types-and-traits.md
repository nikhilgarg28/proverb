# Rust's generic types and traits are usable as such in Proverb

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:26Z
- **Rules or area:** RFC 0234, which is a draft
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "Yep I agree. And maybe we should have rust traits available to proverb - I’d imagine that every rust trait is valid proverb trait with no difference in semantics? If so, we can have proverb types implement rust traits and rust generic code that asks for say T: PartialEq can be written as T: RustType + rust::PartialEq or something? Maybe RustType itself should be rust::Type or something though we need to ensure don’t conflict with rust paths. So maybe we add prelude", in reply to "should Rust's generic types work the same way? A program would write `HashMap<String, u32>` instead of today's `HashMap_String_u32`."
- **Serves:** more functions of Rust crates can be called, with the names that Rust programmers know
- **Recorded in:** RFC 0234, issue `rust-type-parameters`
- **Audit:** decided is that generic types are part of the RFC. Traits and `rust::prelude` are ideas that the draft follows, and aren't accepted yet
