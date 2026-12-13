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
