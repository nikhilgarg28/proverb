# An imported function may return `&str` or a slice only if it comes from Rust

- **Aliases:** —
- **Date (UTC):** 2026-12-31 19:11Z
- **Rules or area:** `rust.types.slices` (proposed)
- **Source:** Nikhil, thread "Migrate large C++ codebases gradually": "let's support &str and slices but I'd prefer to use them only for Rust where the language's own types gurantees str/slice validity". Which element types may cross isn't decided; the draft proposes integers, floats, `bool` and `char`.
- **Serves:** text and slices from Rust need no copy, and no trust in a C header's claim that they are valid
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** a hand-written `import c` stays refused, as today
