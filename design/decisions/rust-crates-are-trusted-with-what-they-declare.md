# What any Rust crate states in `#[proverb::needs(..)]` is trusted

- **Aliases:** —
- **Date (UTC):** 2026-12-31 23:39Z
- **Rules or area:** `rust.rights.stated`
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop", about point 11 of the review of RFC 0228, which would honor the attribute only in crates listed by their path: "Btw I’m least sold on honoring needs only for crates with path (which I assume means local crates)? Aren’t we trusting the crate either way? If so why not trust everything the crate declares"
- **Serves:** a crate from crates.io can be written with Proverb in mind
- **Recorded in:** RFC 0228, issue `rust-crates`
- **Audit:** replaces point 11 of `rfc-0228-changes-after-its-review`. Nikhil asked it as a question, and the thread answered that it is changed so. The trust report lists each such function with its reason
