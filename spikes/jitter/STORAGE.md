# Disk-first execution and the storage contract

The Jitter CLI uses LMDB via heed 0.22 when given `--cache DIR`. The existing file store is available with `--cache-backend files`. Omitting the directory keeps a run in memory. The LMDB adapter opens a fresh environment below `DIR/lmdb-v1`. Existing loose files remain untouched. Use a private local filesystem and never move, truncate, edit or delete a live environment. Rebuild the CLI and library together. The [Proverb driver](../../compiler/crates/driver/README.md) can share a database with Jitter via `PROVERB_KV_DIR`. The disk-first example demonstrates the adapter pattern.

## What Gravel would implement

The [Kv trait](../../jitter/store/src/kv.rs) has two operations. Both use opaque 32-byte keys and owned byte slices. A backend implements its own scheduling and transaction lifetime. No mapped pointer or transaction crosses an await in the LMDB implementation.

| Operation | Required behavior |
|---|---|
| `read_many(keys)` | Read one consistent view. Return one value or miss per key in order, preserving duplicates. Returned data remains valid after a writer commits. |
| `commit(batch)` | Check an optional expected value or absence and apply an ordered set of puts atomically. A conflict returns false and publishes nothing. Failures return errors. A cancelled caller may need to read back the outcome. |

The blanket adapter implements Jitter’s single-key `Store` methods. A storage engine can first implement just `Store` to try artifact caching. Transactional metadata needs the stronger contract. The storage API has no dependency on the source language, symbol naming, fork, LLVM or database handle types.

Keep three kinds of data separate.

- **Immutable records.** Version and domain-separate keys for compiler inputs, query results, erased bodies and native objects. Include every dependency consumed at that stage. Cross-revision hits are safe only when the compiler provides complete identities. Use the bounded 64 MiB `Cached` wrapper here.
- **Mutable state.** Read the current target head directly through the transactional backend. A head can name an immutable root and include a generation number. Compute outside the write transaction, publish relative to the expected generation, and revalidate on conflict. A losing builder must never reset the head to an old revision. The fixture publishes a fixed base once. It does not yet maintain a mutable incremental compiler database.
- **Process state.** Keep pending requests, ORC addresses, relocations, test state and process handles in memory. A one-shot caller can start a template directly with `Pool::prepare`. A future daemon can retain the same compiler and store interfaces and add a resident image cache.

A future compiler adapter should stage content-addressed records in bounded batches, publish the new root only after all required records exist and validation succeeds, and pin that root until tests and outstanding jobs drain. New edits can then update just the affected pages of an index. Reuse across reverts should come from immutable content keys. Treat head loss as a rebuild, and never accept an unchecked program on a missing or corrupt proof receipt.

## Current operational limits

The host opens the environment once and shares clones. Independent CLI processes can access it concurrently. LMDB serializes writes, uses its default synchronization settings and permits 512 readers for a newly created environment. The 4 GiB map is an address-space reservation. There is no automatic resizing, deletion API or garbage collection yet. Records have a 64 MiB payload limit and a BLAKE3 checksum over key and payload. A checksum detects accidental damage to a record. It cannot make hostile native objects or a damaged database safe.

Jitter treats ordinary artifact lookup and write errors as misses or lost writes and counts them in `store_errors`. Explicit database open failures are reported. An adapter must propagate failures for required compiler state or regenerate it from authoritative sources. Dropping a future cannot stop an already running blocking transaction. Prefer short batches. A shared cache coalesces completed results across commands, while simultaneous processes may still duplicate work.

## Fresh-process benchmark

The [raw samples and operation traces](Jitter-LMDB.json) cover 32 edits and 32 unchanged repeats per backend. Each run launches the benchmark host and a new ORC template. Times start immediately after saving the file. For each edit a subsequent run writes identical bytes and should reuse all 18 objects. Each trial verifies the revision marker, the result, 18 private links, 18 promotions, zero store errors and exactly one emission on edits or zero on repeats.

| Case | Median test entry | Median edited function | Median process exit | p90 process exit |
|---|---:|---:|---:|---:|
| LMDB, edit | 33.5 ms | 53.3 ms | 58.8 ms | 102.3 ms |
| Files, edit | 32.2 ms | 48.1 ms | 52.0 ms | 101.5 ms |
| LMDB, unchanged | 31.3 ms | 42.2 ms | 45.4 ms | 82.5 ms |
| Files, unchanged | 28.9 ms | 40.8 ms | 43.4 ms | 82.3 ms |

One initial import of 9,999 unchanging functions and a root took 66 ms in one LMDB batch and 3,661 ms as individual atomic file publications, measured inside the host. The resulting stores contained two files and 10,000 files, respectively. This is one observation per backend. Batching, file count and synchronization policy all differ. The file backend performs atomic renames without fsync. LMDB does synchronous commits. This comparison does not isolate storage engine speed.

The generated Rust program has 10,000 functions including the changed leaf. Both paths know the edited file, selected entry and toolchain version in advance. Both overlap leaf prefetch with image startup, and both retain a memory tier inside each fresh invocation. Timed runs use warm OS pages. The full generated input manifest is moved out of the way after indexing. No Proverb dependency discovery, proof checking, editor handling or cold disk latency is measured. Runs alternate backend order and exclude two warmup rounds. Shared machine load varies.

## Reproduction and replay

Run in this directory on x86-64 Linux with the Jitter prerequisites, a C compiler for bundled LMDB and Python 3. The benchmark uses a temporary private directory.

```sh
cargo test --locked --release
cargo build --locked --release --bin jitter --example disk_first --example replay
python3 examples/disk_first/bench.py --trials 32 --output /tmp/disk.json
target/release/examples/replay /tmp/disk.json
```

[Backend contract tests](../../jitter/store/tests/kv.rs) cover ordered reads, conflicts, reopening the environment, concurrent snapshots and eight processes racing to publish a head. Switch the test opener and replay constructor to try Gravel. The two untimed example traces include keys, operations, value sizes and timings at the LMDB boundary, without source or native bytes. The captured edit made 39 requests, including two writes. The repeat made 36 reads, all hits. Replay synthesizes values of matching lengths, seeds the initial hits and checks the recorded sequence serially. It intentionally omits concurrency, crash simulation and original payload compressibility. Measure those separately.

The most useful next traces would come from real Proverb edits to a function body, a public signature, a shared layout, and a failed proof followed by a revert. Track how many queries fired, how many bytes were read and decoded, and what work delayed the first test. Those observations can guide Gravel's layout and batching decisions before a daemon obscures the cost of reloading state.
