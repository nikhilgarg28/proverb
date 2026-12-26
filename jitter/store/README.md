# jitter-store

Where Jitter keeps compiled functions, and a compiler its other results.
It can be used without Jitter.

Implement [Store](src/lib.rs) for immutable records whose key says all that
their content depends on. [`Memory`](src/lib.rs) and [`Disk`](src/lib.rs)
do that without further dependencies.

## Gravel

The `gravel` feature adds [Gravel](src/gravel.rs), a database in one folder.
See the [pinned source](../../third_party/README.md).

- One process at a time can have it open. `Gravel::open` waits for the
  process before it to let go, for as long as the caller says.
- Four shards, under `gravel-4-v1`, belong to two threads. These read files
  themselves, which suits a local cache that is mostly in memory. A shard
  is recovered when it is first used. `Gravel::prepare` does that ahead.
- If its folder is damaged, or someone deleted a part of it, `Gravel::open`
  begins a new database there.
- Every record has a checksum over its key and payload. A damaged one
  counts as absent in `read_many` and is an error in the other reads.
  `Gravel::read_pinned` returns a slice of the response instead of a copy.
- `Gravel::publish` writes records that stand on their own. If it fails,
  some of them may be there. The log is synced once a second, so a crash
  can lose the last ones.
- `Gravel::trim` keeps the database to the budget that it was opened with.
  It removes whole runs, the one that was read or written longest ago
  first.
- `Gravel::shutdown` syncs the logs. After 8,192 or more records it writes
  them as runs, so that the next process need not replay them.

Run `cargo test --locked -p jitter-store --features gravel` from `jitter/`.
