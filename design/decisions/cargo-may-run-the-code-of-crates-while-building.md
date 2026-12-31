# Building a package that uses Rust crates may run their build scripts and macros

- **Aliases:** —
- **Date (UTC):** 2026-12-31 19:30Z
- **Rules or area:** `rust.package` (proposed)
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "Yep sure, works", on "I'd let cargo run the crates' build scripts and macros, because much of crates.io needs them [..] It does mean that building your package runs their code."
- **Serves:** much of crates.io can be used
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** Proverb's own packages still run no code while building
