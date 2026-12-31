# Cargo's own commands run as `proverb cargo`, and the bridge has commands of its own

- **Aliases:** —
- **Date (UTC):** 2026-12-31 22:23Z
- **Rules or area:** `rust.bridge` (proposed)
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "I'd rather have proverb cargo <cmd> where cmd is subset of commands exactly as taken by cargo maybe with one extra to show bridge info? Or maybe proverb bridge is separate command namespace?"
- **Serves:** a person who knows Cargo knows these commands
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** Nikhil left open where the bridge's command goes. `proverb bridge show`, and the first two commands `tree` and `update`, are the RFC's
