# RFC 0151 accepted: a runtime is a `Policy` and a `Driver`, std has the I/O that libraries must agree on, and a simulator replays a test exactly

- **Aliases:** —
- **Date (UTC):** 2026-12-26 08:30Z
- **Rules or area:** `rt.parts`, `rt.policy`, `rt.driver`, `rt.nested`, `rt.own.loop`, `rt.io`, `std.io.read`, `std.io.modules`, `std.io.close`, `std.io.print`, `text.debug.late`, `std.io.ready`, `std.io.receive`, `std.io.many`, `std.io.linux`, `sim.check`, `sim.world`, `sim.repeat`, `trust.import.roots.direct`
- **Source:** the owner, in the project thread "Design concurrency for Proverb": chose "Accept all four" when asked "Accept the four concurrency RFCs (0134, 0150, 0151 and 0049) now?"
- **Serves:** libraries that work with any runtime, and tests that can be repeated
- **Recorded in:** RFC 0151, issues/runtimes-io-and-simulation.md
- **Audit:** The roots it uses are those of RFC 0019, which is still a proposal
