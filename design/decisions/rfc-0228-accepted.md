# RFC 0228 is accepted: Rust crates in a Proverb program

- **Aliases:** —
- **Date (UTC):** 2026-12-31 22:57Z
- **Rules or area:** `rust.*`
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop", asked whether to accept RFC 0228 as it stood: "Yep I accept the rfc. Btw should the command be bridge show or bridge status? We can also add commands like bridge generate etc"
- **Serves:** bringing as many Rust crates as possible into Proverb
- **Recorded in:** RFC 0228, issue `rust-crates`
- **Audit:** `proverb bridge status` and `proverb bridge generate` were added to `rust.bridge` after the acceptance, from the same message. What they print is the RFC's choice. That a cancelled fiber's call has no result yet stays open until there are fibers
