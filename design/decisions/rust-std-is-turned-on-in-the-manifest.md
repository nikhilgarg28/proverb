# A package turns on Rust's `std` in its manifest, or by listing a Rust crate

- **Aliases:** —
- **Date (UTC):** 2027-01-01 19:35Z
- **Rules or area:** `rust.std` (proposed)
- **Source:** Nikhil, project chat: "I think it's better to make the option the authority - use without option fails", and "yep agree" to: off by default, and a package that lists a Rust crate keeps getting Rust's `std` without asking
- **Serves:** Rust is downloaded and linked only where a manifest says so
- **Recorded in:** RFC 0249, issue `rust-std-without-a-crate`
- **Audit:** how the line is written and the name `rust::std` are not decided here
