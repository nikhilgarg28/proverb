# jitter-store

This crate can be used without Jitter, LLVM or a language frontend.
For a custom backend, depend on `jitter-store` with `default-features = false`.
This leaves the memory and file stores available and omits heed and LMDB.

Implement [Store](src/lib.rs) for immutable artifacts. Implement [Kv](src/kv.rs)
for transactional metadata. Every `Kv` also implements `Store`.

- `read_many` reads a single snapshot, preserving input order, duplicates
  and misses. Owned values outlive the transaction.
- `commit` compares an optional guard and applies all puts in order in the
  same transaction. A false result means no change. A cancelled operation
  can have committed, so re-read the head before retrying.
- Keep compilation outside transactions. Include a generation in mutable
  heads when equal values can recur. Use separate versioned keys for each
  stage. Validate the dependencies of a cached result before reusing it.

The default `lmdb` feature supplies [Lmdb](src/lmdb.rs) on 64-bit Unix.
Open the environment once per process on a private local filesystem and
share clones. Every process must follow LMDB locking. Never truncate,
replace or externally edit a live database file or reuse a mapping after
fork. Child processes request artifacts from the host.

Run `cargo test --locked -p jitter-store` for the LMDB tests. Adapt the
[conformance tests](tests/kv.rs) to another backend by replacing `open`.

## Publishing erased IR

The compiler chooses a versioned format, supplies the instance name, immutable
input bytes and environment digest, and returns one complete packed record.
During execution Jitter owns lookup, coalescing and publication. Its compiler
callback never writes a second copy. An eager build can call
`IrSlot::new(compiler, name, input, environment).publish(store, bytes)`
directly without a JIT service. Use the same compiler identity and inputs
as the lazy path. A native backend change leaves this slot reusable.

## Gravel artifacts

Enable the `gravel` feature to use [Gravel](src/gravel.rs). See the
[pinned source](../../third_party/README.md). Give `Gravel::open` a
private local cache root and the number of owner threads. It keeps 16
logical shards under `gravel-v1`. The driver uses `Gravel::open_compact`
with two owners and four logical shards under `gravel-4-v1`. The compact
layout accepts one to four owners. Both layouts divide a 64 MiB active
WAL rotation budget across their shards. A second process cannot open
the same directory while the first owns it. Per-shard recovery is lazy.

The compact client targets a local development cache with resident data.
It uses Gravel's `Inline` backend for point and batch reads and for
recovery reads on first access. The dedicated shard owner reads markers,
manifest, indices and WAL data directly, saving a queue and wakeup on
each dependent read. Cold files or long WALs can stall other work on
that owner.
The wide client keeps Gravel's automatic backend selection. This choice
preserves record formats, verification, WAL repair and checkpoints.

The compiler fills its new cache on first use. Existing `gravel-v1`
directories remain available to earlier binaries. The two layouts share
neither locks nor records. No files are migrated or deleted.

A caller expecting a wide restore can run `Gravel::prepare` concurrently
with its first reads. Each owner resolves its existing shards via metadata
queries. An absent shard stays absent until publication. A failed probe
leaves retry and errors to the actual read. Join before sampling counters
or shutting down. The driver opts in on a session's initial explicit
snapshot edit. This can recover some shards the edit never reads.

Share the handle across workers. Until all shards have seen a read, the
adapter also hashes keys for first-read accounting. Use `Gravel::read_pinned` to
retain the validated payload as a slice of the response buffer. This
view owns a reference to the allocation and can outlive a replacement
or shutdown. It can keep more memory live than the payload itself.
The compiler uses it for source archive heads, directories and pages.
Other compiler reads can request a vector and Jitter receives shared
bytes. All paths verify the checksum over the key and payload and
enforce the same size limit.

`Gravel::read_many` routes ordered point reads through Gravel's
`get_many`. Duplicates keep their input positions. A damaged record
invalidates its own slot. Transport failure lets the compiler fall back
to point reads. A batch provides no shared snapshot.

`Gravel::publish` uses `put_many` with independent acknowledgements by
shard. Each typed entry has its own key and dependency validation. Proof
plans are hints replayed against current inputs. Packed IR and native
objects each have a complete artifact key. An absent row costs reuse.
A failed batch may leave successful rows in the cache. This is a
`Store` implementation. Guarded writes and atomic multi-key snapshots
still require a compatible `Kv` implementation.

After draining services call `shutdown` to join owners. Small sessions sync
the active write-ahead logs. At an average of 2,048 successful row
publications per logical shard in one owner lifetime (8,192 total for
the driver, 32,768 for the wider layout), shutdown also flushes open
shards to immutable runs
so the next process can skip replaying a bulk build. Request statistics
resets leave this counter intact. This is a throughput heuristic. It
does not affect visibility, key validity or the durability contract.
A crash can lose recent entries. Keep the database out of guest processes.
Run `cargo test --locked -p jitter-store --features gravel` from `jitter/`
for lock contention, partial batches, record validation, process exit
and WAL recovery with a different number of owners.

`Store::preload` is optional. Return matching positions, including misses
and duplicates, for independent native keys. Gravel filters large objects
before copying them into retained buffers. It may still read their full
records. The separate `jitter/start/v1` key is a replaceable list of read
hints with no authority over artifact selection. Writes may race or be
lost. No snapshot or transaction ties a hint to the immutable objects.
