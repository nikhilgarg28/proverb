# Each release of Proverb works with one fixed version of Rust, which its bridge to Rust crates uses

- **Aliases:** —
- **Date (UTC):** 2026-12-31 19:35Z
- **Rules or area:** `rust.package` (proposed)
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "Yes, we should fix a rust version", on "do we ship a fixed Rust version with Proverb, or use the one you have installed? I'd fix one."
- **Serves:** the bridge uses rustc's own library, which changes with each release
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** how it reaches the user, inside Proverb's download or through rustup, is not decided
