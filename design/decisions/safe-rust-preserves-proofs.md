# Outside Rust must use `unsafe` to break anything Proverb proved about generated code

- **Aliases:** —
- **Date (UTC):** 2027-01-01 22:44Z
- **Rules or area:** `rustout.safe`, `rustout.barrier`, `rustout.construct`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 22:44:39Z, “So the rule is that generated code can't break unless the user falls to unsafe rust”
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md) (proposed), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** Applies also to hidden items, feature combinations and tests. The particular unwind barrier in RFC 0248 is a proposal.
- **Superseded by:** [The test unwind exception](rust-test-unwind-exception.md) for unwinding in the test configuration only.
