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

## Gravel artifact probe

[Gravel main ad085f4](https://github.com/nikhilgarg28/gravel/tree/ad085f4e71347a69d48d43f34c0a4c4f14d03e054b5275cde538e70b52719688)
has the same source tree as PR 2 at 4fab684. The standalone
[adapter probe](probes/gravel.rs) exercises `Store` and `IrSlot` with four
callers, eight shards and 256 synthetic 4 KiB payloads. It checks cold
misses, writes and reads at ordinal zero with two owners, then closes
and reads every slot after reopening with one owner.

Cargo 1.100.1 cannot fetch this SHA-256 Git repository using either
libgit2 or the Git CLI. Even an optional dependency affects resolution.
The crates.io package named gravel is unrelated. Keep the probe outside
the workspace dependency graph until a Cargo-compatible distribution
is available. LMDB remains the persistent backend.

Run from the repository root with a local checkout of that revision
at `../gravel`. The probe builds in a separate temporary package.

```sh
probe=$(mktemp -d)
cp jitter/store/probes/gravel.rs "$probe/main.rs"
cat > "$probe/Cargo.toml" <<EOF
[package]
name = "gravel-probe"
version = "0.0.0"
edition = "2024"
[[bin]]
name = "probe"
path = "main.rs"
[dependencies]
gravel = { path = "$PWD/../gravel" }
jitter-store = { path = "$PWD/jitter/store", default-features = false }
anyhow = "1"
async-trait = "0.1"
bytes = "1.10"
tempfile = "3"
tokio = { version = "1", features = ["rt", "macros"] }
EOF
cargo run --manifest-path "$probe/Cargo.toml"
```

This establishes clean reopen only. Before using real artifacts, apply
the record checksum and size checks, exercise interrupted writes and
compaction, and compare against a cold compile. Forked tests must keep
requesting artifacts from the host. Concurrent compiler processes need
an owner or an explicit fallback when the directory is busy.

### Shard routing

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


The current driver uses single reads and unguarded batches. Audit each
publication for independent recovery before splitting those batches.
Reserve `Kv` for engines that can compare a guard and publish all writes
atomically, including across processes. A get followed by an update
cannot implement that contract.
