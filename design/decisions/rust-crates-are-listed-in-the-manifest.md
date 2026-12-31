# Rust crates are listed in Proverb.toml, in the scopes of other dependencies; Cargo resolves them, the bridge is generated at build time, and Proverb downloads its own Rust

- **Aliases:** —
- **Date (UTC):** 2026-12-31 21:19Z
- **Rules or area:** `rust.package`, `rust.resolve`, `rust.toolchain`, `rust.bridge` (proposed)
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "Yes to everything except maybe rust dependency should be an entry in scoped section like for dev vs non dev", on a proposal with `[rust-dependencies]` in `Proverb.toml`, a package's own Rust as one more crate there, Cargo resolving one set for the whole program with its lock file checked in beside `Proverb.lock`, a bridge that is generated in `target/` and never edited or checked in, and Proverb downloading its fixed Rust version at the first need
- **Serves:** a line from a crate's README works as it is, and two packages share a crate's types
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** read as the tables `[dependencies.rust]` and `[dev-dependencies.rust]`; that spelling is the RFC's, not in Nikhil's words. Where the lock is kept was decided later, in `cargo-lock-is-kept-in-proverb-lock.md`
