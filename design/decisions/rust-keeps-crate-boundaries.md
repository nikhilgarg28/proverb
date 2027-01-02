# Keep one Rust crate per Proverb crate and share a dependency through its own library crate

- **Aliases:** —
- **Date (UTC):** 2027-01-01 22:42Z
- **Rules or area:** `rustout.modules`, `rustout.identity`, `pkg.target`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 22:42:50Z, following the answer at 22:28:45Z against separate copies, Nikhil clarified that package and crate now mean what they mean in Rust
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md) (proposed), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** Replaces [modules](proverb-dependencies-are-rust-modules.md) and [one implementation](rust-libraries-reexport-one-implementation.md). The unit of sharing is the resolved library crate.
