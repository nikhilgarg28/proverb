# Reading packed IR in Jitter

On this machine, validating and walking 1,000 functions with eight additions
took 2.15 ms with the indexed reader and 4.68 ms with the Postcard reader.
The index increased record size by 7.1%. **The end-to-end experiment did
not resolve a change in test latency.** The edit workload opened just one
record, and even the profile switch opened less than 18 KB.

## Codec

Median of 41 timed batches after one warmup, alternating order. Times in
milliseconds and sizes in bytes cover the **whole batch of 1,000**.
[Raw medians in nanoseconds](packed-codec.csv).

| Adds per function | Reader | Bytes | Pack | Open | Open and walk |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 0 | Postcard v4 | 50,762 | 0.382 | 1.401 | 1.464 |
| 0 | Indexed v5 | 54,762 | 0.360 | 0.454 | 0.547 |
| 8 | Postcard v4 | 169,766 | 1.263 | 4.728 | 4.683 |
| 8 | Indexed v5 | 181,766 | 1.194 | 1.491 | 2.147 |
| 64 | Postcard v4 | 1,004,586 | 6.248 | 25.656 | 25.071 |
| 64 | Indexed v5 | 1,270,586 | 5.980 | 9.313 | 12.571 |

Both readers start with the same verified unit plans and warm fingerprints.
Each function initializes a local, performs the specified number of wrapping
adds, then returns it. Each format has its own memory-mapped file without
padding between records. Mapping, verification of the source program, plan
construction and fingerprinting are outside the timers.

- Pack produces a fresh byte vector.
- Open includes revision validation. V4 reconstructs an owned unit. V5
  compares the entire record against the current plan and borrows the header
  from that plan. Validation remains linear in record size.
- Open and walk times a separate run including open, block iteration and
  looking up each statement. The indexed reader decodes fields on demand.
  Independent medians can differ slightly in either direction.

Outside the timers the example requires byte-identical Cranelift objects for
ten sampled functions per workload at each of two optimization settings.
The 64-add case pays 26.5% more space, partly because each statement offset
and each list length now takes two bytes. These are synthetic straight-line
bodies, so the size ratios need not hold for other code.

## End to end

The baseline is the unmodified driver at `57ee3ccb`. The candidate uses
indexed IR by default under `--jitter`. Each test checks the result of a chain
of 128 functions calling a leaf. One sequence consists of four separate
`proverb test --jitter --timings -j 2` processes on one temporary project
and LMDB directory. Each driver gets a fresh directory for each pair.
We discarded one warmup pair and alternated which driver ran first for 16
measured pairs. [All 128 process measurements](packed-jitter.csv) include
the test harness's `test-children` timer and cache counters.

| Case | Postcard wall ms | Indexed wall ms | Paired change | 95% interval | Cache activity per run |
| :--- | ---: | ---: | ---: | ---: | :--- |
| Fresh dev cache | 935.83 | 892.40 | −4.0% | −10.3% to +5.6% | 137 IR misses |
| Switch to release | 732.24 | 757.33 | +1.8% | −2.3% to +6.3% | 134 IR hits, 1 miss, 135 native emits |
| Repeat release | 524.57 | 492.87 | −3.2% | −11.6% to +1.5% | 135 native hits, no IR reads |
| Edit one leaf | 513.11 | 522.22 | −4.8% | −12.4% to +12.7% | 134 native hits, 1 IR miss |

Wall times are medians from process invocation through exit, including the
frontend and test execution. They do not measure time to the first instruction.
The paired column takes the median of `100 * (indexed / postcard - 1)` within
pairs, which can differ in sign from the comparison of the two separate
medians. Each interval resamples those 16 percentages with replacement
10,000 times and takes sorted median entries 250 and 9,749 (zero-based,
Python `random.Random(42).choices` restarted for each case).

The profile switch forces native regeneration while reusing most IR.
The edit changes `x ^ 1` to `x ^ 2 ^ 3` without changing the result or
signature. The script fails on a wrong result, fallback or unexpected reuse.
The native-hit run skips the codec entirely and gives a sense of the noise.
This measures the actual Jitter store, which still copies LMDB values out of
the read transaction. Zero-copy here covers the step from record bytes to
Cranelift's view of the body. The codec example separately exercises direct
reads from mapped bytes.

## Reproduce

Linux x86-64, Intel Xeon Platinum 8573C, four CPU quota, unpinned,
Rust 1.100.1, LLVM 19. Use the Jitter build prerequisites in the driver
README. From `compiler/` with the workspace's normal local target directories
and a shared standard library, run

```sh
work=$(mktemp -d)
git worktree add --detach "$work/base" 57ee3ccb
(cd "$work/base/compiler" && cargo build --locked --release -p proverb-driver --features jitter --bin proverb)
cargo build --locked --release -p proverb-driver --features jitter --bin proverb --example packed
export PROVERB_SYSROOT="$work/sysroot"
export PROVERB_CACHE_DIR="$work/cache"
mkdir -p "$PROVERB_SYSROOT" "$PROVERB_CACHE_DIR"
target/release/examples/packed > "$work/codec.csv"
python3 crates/driver/examples/jitter.py "$work/base/compiler/target/release/proverb" \
    target/release/proverb --functions 128 --pairs 16 > "$work/jitter.csv"
git worktree remove "$work/base"
```
