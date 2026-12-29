# Close the HashMap performance gap on keyed workloads

- **Kind:** task
- **Status:** later
- **Blocks:** a claim of runtime parity with Rust std
- **Rules:** `gen.std.map`

## Goal

Measure and reduce the time and memory needed by a keyed HashMap while
keeping the public proof obligations and guarantees. Track correctness
of the directory separately in [the proof task](hash-map-directory-proof.md).
Automatic key generation is tracked in [the entropy decision](hash-map-entropy.md).

## Required behavior

Compare like workloads on one host, with the same key and value widths,
hit rates, allocation policy and load. Include both growth and reserved
construction, hits, misses, mixed traffic, removal and reinsertion, tuple
keys and long strings. Report time, bytes per live entry, allocations,
probe counts and cache behavior. Check generated code for bounds checks,
copies and hashing costs before attributing a difference to safety checks.
Compare checked absence with fast misses separately.

Keep keyed hashing available. Never improve a comparison by silently
switching to a deterministic hasher, relying on a stronger allocator or
removing an observable postcondition.

## Verification

Run `python3 perf/hash-map/compare.py --proverb /path/to/proverb --keyed --extended --samples 15`
and repeat without `--keyed`. Record toolchains, hardware, input sizes,
variance and all rows, including regressions. Verify checksums and run
the positive and negative std clients at both pointer widths. Include a
profile and a reproducible before and after comparison with each change.

## Log

### 2026-12-29, public API work

The earlier keyed comparison (#987) found more work on hits, mixed
traffic and churn than on misses relative to Rust. The owner prioritized
the public API and client proofs for this pass. No new timing run here.
