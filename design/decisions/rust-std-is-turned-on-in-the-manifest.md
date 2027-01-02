# A package turns on Rust's `std` in its manifest, or by listing a Rust crate

- **Aliases:** —
- **Date (UTC):** 2027-01-01 19:35Z
- **Rules or area:** `rust.std` (proposed)
- **Source:** Nikhil, project chat: "I think it's better to make the option the authority - use without option fails", and "yep agree" to: off by default, and a package that lists a Rust crate keeps getting Rust's `std` without asking. At 19:52Z, in the thread "Brainstorm deeper Rust interop", "Yes to all" to the line `std = true` in `[dependencies.rust]` and to the name `rust::std`
- **Serves:** Rust is downloaded and linked only where a manifest says so
- **Recorded in:** RFC 0249, issue `rust-std-without-a-crate`
- **Audit:** —
