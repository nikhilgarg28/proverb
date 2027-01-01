# RFC 0228 changes in 15 points after a second review

- **Aliases:** —
- **Date (UTC):** 2026-12-31 23:26Z
- **Rules or area:** `rust.*`
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "This makes sense", in reply to "Shall I make all 15 changes as recommended in PR 1196, and write up those four additions as a proposal for you to accept?" [The 15 changes](https://github.com/nikhilgarg28/proverb/pull/1196#issuecomment-8267926565)
- **Serves:** a Proverb program that calls Rust can't read freed memory
- **Recorded in:** RFC 0228, issue `rust-crates`
- **Audit:** point 11, about who may use the attribute, was withdrawn 13 minutes later (`rust-crates-are-trusted-with-what-they-declare`). The answer is read as a yes to both questions. The four additions are only to be proposed. For point 5, only a type that isn't `Send` in Rust is tied to its thread, which is narrower than lacking `Send` in Proverb
