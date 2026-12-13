# Matrix and sieve release controls

Keep the original `optimized` loops as compiler regression tests. Use the
extra variants to see how close the languages get with matched source
changes. All variants use the normal input, setup, checksum and reference
checks. Rust uses safe indexing throughout. Proverb uses checked programs
with no explicit SIMD.

| Workload | Change from optimized | Proverb µs | Rust µs |
|---|---|---:|---:|
| matmul/optimized | One row at a time | 3.566 | 17.301 |
| matmul/pairs | Accumulate two rows for each load of B | 3.187 | 3.329 |
| sieve/optimized | Odd candidates, u32 flags | 22.545 | 43.245 |
| sieve/byte | Same loop with byte flags | 24.167 | 17.562 |
| sieve/split | Mark through 181 and sum the remaining odd candidates, u32 flags | 16.281 | 15.621 |
| sieve/small | Split with byte flags | 8.668 | 8.767 |
| sieve/odd | Split with a byte per odd number | 8.083 | 8.506 |

Medians pool two batches of eleven shuffled rounds on CPU 2 of a shared
AMD EPYC 9V74 VM with native targeting, Proverb LLVM 19 and Rust 1.100.1
LLVM 23.1.5. [First batch](records/kernels.json),
[repeat](records/kernels-repeat.json) and [per-batch medians and static
instruction counts](records/kernels.csv) come from the original two-language
experiment before adding the C controls. The records call the optimized
sources `original`. Differences of a few percent are within the variation
seen here. Neither original Rust kernel contained a panic path for indexing.

## What changed in the inner loops

Proverb's matrix loop broadcast a coefficient from A and used two
`vpmulld` and `vpaddd` chains on consecutive halves of a B row. Rust fully
unrolled the 32-column loop and vectorized across the reduction axis.
That meant a 128-byte stride down B, 128 static `vpgatherqd` instructions
and 32 horizontal reductions per output row. The Rust function occupied
10,801 bytes versus 974. With `pairs` Rust generated 1,184 bytes and no
gathers. Just limiting full unrolling on the original Rust source with
`-Cllvm-args=-unroll-full-max-count=16` gave 3.426 µs.

The original Rust sieve used masked `vpscatterqd` stores for marking.
With `-Cno-vectorize-loops` it took 27.087 µs. That switch also changed
unrolling. The split loop retained scatters but enabled a vectorized
branch-free count. The cutoff follows from 181² ≤ 32,768 < 182².
In `odd`, index i denotes 2i + 1, so marking starts at floor(p² / 2)
and advances by p. This reduces the flag array to 16 KiB.

These results support testing loop structure and data layout before
changing global optimizer settings. There was no need for a stronger
language guarantee to close either gap.

## Repeat with the suite

From the repository root, select an available CPU and a driver built with
LLVM. The runner also measures C, Rust with overflow checks and Proverb dev.

```sh
python3 perf/runtime/run.py --proverb compiler/target/release/proverb \
  --target-cpu native --cpu 2 --only matmul --only sieve
```
