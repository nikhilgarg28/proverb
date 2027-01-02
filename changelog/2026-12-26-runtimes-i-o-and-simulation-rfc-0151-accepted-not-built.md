# Runtimes, I/O and simulation (RFC 0151, accepted, not built)

2026-12-26

- A runtime is a `Policy` and a `Driver`, and std has the rest (`rt.parts`).
- std gets files, sockets, time, processes and channels, with one `Read` and one `Write`. Printing lists `&mut Suspend`,
  and `debug!` never waits (`std.io.print`, `text.debug.late`).
- `sim::check` runs a test with made-up time, network and disk, and replays it from its seed
  ([chapter 151](../spec/151-proposed-runtimes-and-io.md)).
