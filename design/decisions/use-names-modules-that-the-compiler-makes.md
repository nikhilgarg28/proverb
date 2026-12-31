# `use` also names a module that the compiler makes from foreign code; `import` is for declarations that a person writes

- **Aliases:** —
- **Date (UTC):** 2026-12-31 19:35Z
- **Rules or area:** `rust.names` (proposed); ch16 `mod.use.c`
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "I'm okay with your principle for 'use' - so effectively rust interop is first class and C/CPP are second class because bridge is written by the user", on "`import` when you write the declarations and vouch for them, `use` when the compiler generates the module"
- **Serves:** a Rust crate is used like a Proverb module, and a claim that a person makes about foreign code stays visible
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** narrows [the decision of 2026-12-23](foreign-blocks-name-their-language.md), by which `use` was for Proverb modules only. `import c` doesn't change
