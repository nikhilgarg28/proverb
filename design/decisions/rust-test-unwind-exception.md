# Print plain calls and allow a test unwind to break a proved fact while preserving memory safety

- **Aliases:** —
- **Date (UTC):** 2027-01-02 03:21Z
- **Rules or area:** `rustout.safe`, `rustout.unwind-safety`, `rustout.reentry`, `rustout.feature`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-02 03:21:09Z, “Yep makes sense.” in reply to plain calls and the single exception for unwinding tests
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** Narrows the [safe Rust guarantee](safe-rust-preserves-proofs.md) only for a panic unwinding through generated code in the test configuration. A consumer can enable it in a shipped program.
