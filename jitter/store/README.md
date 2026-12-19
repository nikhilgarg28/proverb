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

## Gravel adapter plan

[Gravel at 0212ef3](https://github.com/nikhilgarg28/gravel/tree/0212ef397b4df089eb30f32a160aea2c11d5eaa0)
can address a record by byte key and ordinal. Use the full 32-byte
artifact key at ordinal zero. Keep compiler revisions, dependency lists
and instance identities in their existing versioned records. This lets
the compiler and Jitter share the engine without depending on table
layout or compaction order.

Start with disposable copies of immutable artifacts through `Store`.
Verify the record checksum and size before exposing bytes. Exercise
flush, restart, and interrupted writes against a second, cold compile.
This Gravel revision documents incompatible flush and recovery formats.
Keep LMDB as the persistent default while that gap remains.

For mutable compiler metadata, implement `Kv` only when one read view
covers the entire key list and a guard plus all writes can commit
atomically across processes. A separate get followed by a batch write
can overwrite another compiler's newer head. If a single service owns
the database, route every client through that service and test competing
processes through it. Run the same conformance suite with a forced flush
before reopening and after compaction. The host owns database handles
throughout. Forked tests continue to ask the host for artifacts.

### Shard routing and readiness

[Gravel PR 2](https://github.com/nikhilgarg28/gravel/pull/2) at
`4fab684` exposes a borrowed `ShardClient`. A local checkout passed
a direct-channel smoke test with four callers, eight shards and 256
32-byte keys carrying 4 KiB values. All keys survived close and reopen
with the owner count reduced from two to one. This checks clean reopen
only. The branch is ahead of Gravel main. Cargo 1.100.1 failed to fetch
its SHA-256 Git repository with both libgit2 and the Git CLI. A published
package or a Cargo-compatible source is needed for a portable dependency.

Share one host-owned `ShardedDB` across scoped workers. Its point lookup
hashes the full key once and sends directly to the owner. For a pipeline
of outstanding requests, borrow shard endpoints and submit `send_get`
with one reply per key. Routing with `shard_for` and then `send_get`
currently hashes each key twice. Benchmark this against `get_many` for
independent reads. Never derive a shard ID from the compiler worker ID.
A single worker can request records from many shards.

The sharded API permits one shard per write batch. Partition independent
artifact writes by shard and treat missing records as misses. Its
`get_many` can mix versions, so it cannot provide the snapshot promised
by `Kv`. Drain requests and close the database before releasing the host.
