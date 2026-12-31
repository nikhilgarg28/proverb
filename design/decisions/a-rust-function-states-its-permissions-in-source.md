# A Rust function states in its source which permissions a call needs, and one that states nothing needs all of `Rust`

- **Aliases:** —
- **Date (UTC):** 2026-12-31 19:21Z
- **Rules or area:** `rust.rights.stated`, `rust.waits` (proposed)
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "what if we had annotations on rust fns that were used to decide what permissions to give", "or maybe not verified, just trusted I guess", "I'd like to avoid (4) if possible and keep syntax for (3) in source, not in toml if possible", and on the proposed attribute: "this directionally makes sense - though we may want to evolve defaults etc later". So the direction is agreed; the defaults (all of `Rust`, which has `Deadlock`, and no `Suspend`) may change.
- **Serves:** the claim is beside the code that it is about, and no list of waiting functions is kept in the manifest
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** the claims are trusted; checking them is later work
