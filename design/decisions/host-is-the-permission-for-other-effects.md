# One root permission, `Host`, stands for every effect on the operating system that no other root covers, and calls into Rust need it

- **Aliases:** —
- **Date (UTC):** 2026-12-31 18:44Z
- **Rules or area:** `perm.root`, `rust.rights` (proposed)
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "I'm okay with (1) and (2)", where (2) was "I'd accept one permission, `Host`, for any effect on the operating system that nothing else covers, and put it in `Rust`". The other seven roots of RFC 0019, such as `Fs` and `Net`, are not decided and can come later.
- **Serves:** a signature shows that a function may do I/O
- **Recorded in:** RFC 0228 (draft), issue `rust-crates`
- **Audit:** RFC 0019 stays a proposal
