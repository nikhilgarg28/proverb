# Generated Rust keeps the safe function and puts the C entry in a separate module behind the opt-in `c-api` feature

- **Aliases:** —
- **Date (UTC):** 2027-01-01 21:42Z
- **Rules or area:** `rustout.symbol`, `rustout.projection`, `trust.abi.export`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 21:42:07Z, “This is great” in reply to the safe Rust function and separate C entry behind `c-api`, off by default
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md#c-imports-and-exports) (draft), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** The safe `pub fn` exists only when the C entry meets the Rust caller rules. The C adapter comes in a later build step. This direction does not accept RFC 0248.
