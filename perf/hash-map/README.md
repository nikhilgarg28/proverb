# HashMap comparison with Rust std

Run `python3 perf/hash-map/compare.py --proverb /path/to/proverb` with
a release compiler, Python 3 and rustc on the same host. The driver selects
this checkout's std explicitly. Use `--size 4096` for a smaller table and
`--samples 11` for more repetitions. The size must be a power of two.

Each process builds a fresh map of 65,536 distinct u64 keys and values by
default. Multiplication by an odd number permutes the keys. Queries visit
indices in a second permutation so the dense entries are read out of order.

* Growth builds and releases 32 maps, starting empty and without reserving.
* Hits query all keys 64 times. Misses query a disjoint range.
* Mixed passes alternate one present key and one absent key.

The driver adjusts the round and pass counts for other sizes. Both programs
check the sum of the map lengths and observed values against an independent
calculation, using one for missing values. A wrong result stops the run.
Each row reports median elapsed milliseconds for complete processes, including
startup, allocation and cleanup. Compilation and one warmup per executable
are excluded. Timing order alternates. Ratios below one favor Proverb.

Rust uses `std::collections::HashMap` with its randomized default builder
and `rustc -O`. Proverb uses LLVM release mode, Malloc and its deterministic
default hasher. This comparison covers integer workloads with trusted keys.
It does not measure hash-flood resistance, memory consumption, or long keys.
At the default size the Proverb directory is half full. Other loads and
allocators can change the results.

## Keyed and extended runs

Run `python3 perf/hash-map/compare.py --keyed --extended --samples 15`
with the same compiler as above. Drop `--keyed` to run the same cases
with the deterministic hasher. Use `--only churn` to isolate one row.

`--keyed` draws two 64-bit test words from Python's system random source
once per invocation. The generated programs use `HashMap::with_keys`.
The key is embedded in the benchmark binary and reused across processes.
Treat it as public. This measures the cost of keyed hashing and excludes
entropy acquisition. Rust initializes its normal RandomState at runtime.
The measurements do not establish security, and constant keys can allow
the optimizer to precompute part of initialization.

`--extended` adds three workloads.

* Pair uses two-word keys with a shared first component for each group
  of 256 keys. Half the queries miss.
* Loaded uses 1.5 times the requested key count. This fills Proverb's
  directory to 75% at the default size. The query stride is coprime to
  the larger count. Half the queries miss.
* Churn removes each binding and immediately reinserts it with the
  returned value. Both implementations require successful removal,
  fresh insertion and the expected sum of the removed values.

The first four rows use scalar keys. In every case compilation and a
warmup run precede timing. For a stable comparison keep the machine
idle and pin the driver to one CPU where supported.
