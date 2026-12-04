# Runtime comparison after integer operations

Direct shifts cut optimized Proverb Ackermann from 9.47 to 2.88 ns per call in dev and from 2.31 to 1.43 ns in release. The release result is at the 1.40 ns harness floor, alongside C and Rust. The updated optimized Collatz loop took 36% less time in dev and 4% less in release. Fibonacci release time was essentially unchanged.

The two runs used the same Proverb binary from PR #67 (`63507ee`), the same C and Rust sources, and the same inputs. Each ran nine shuffled rounds on logical CPU 0 of a shared Intel Xeon Platinum 8573C host. C used GCC 14.2 at O3, Rust used rustc 1.100.1 at O3, and Proverb dev and release used Cranelift and LLVM 19 O3, respectively. The checked Rust column enables overflow checks. Proverb retains its arithmetic checks in both profiles. See the [benchmark methodology](README.md).

## Updated comparison

Median elapsed time per kernel call. The runner times the call loop and includes the cost of allocation inside a kernel. It excludes compilation, process startup, and validation.

| Workload | Variant | Unit | C O3 | Rust O3 | Rust O3 checked | Proverb dev | Proverb release |
|---|---|---|---:|---:|---:|---:|---:|
| Fibonacci | Idiomatic | ms | 7.641 | 17.196 | 30.600 | 41.494 | 30.838 |
| Ackermann | Idiomatic | ms | 1.746 | 3.719 | 4.824 | 16.676 | 4.740 |
| Collatz | Idiomatic | ms | 20.206 | 14.659 | 26.304 | 68.471 | 27.041 |
| Fibonacci | Optimized | ns | 7.925 | 4.890 | 10.090 | 97.764 | 10.409 |
| Ackermann | Optimized | ns | 1.420 | 1.437 | 1.424 | 2.879 | 1.427 |
| Collatz | Optimized | ms | 0.845 | 0.577 | 1.063 | 42.638 | 19.921 |

Proverb release is within 4% of checked Rust on the three idiomatic workloads. In optimized Collatz, C and Rust reuse stopping times in a memo table. Proverb still walks each trajectory, so the gap includes the difference in work performed. Optimized Ackermann is close enough to the call overhead that the differences among the three release implementations are below the precision of this run.

## Effect of the Proverb source changes

| Updated workload | Unit | Dev before → after | Release before → after |
|---|---|---:|---:|
| Fibonacci optimized | ns | 99.09 → 97.76 | 10.39 → 10.41 |
| Ackermann optimized | ns | 9.47 → 2.88 | 2.31 → 1.43 |
| Collatz idiomatic | ms | 85.38 → 68.47 | 27.68 → 27.04 |
| Collatz optimized | ms | 66.17 → 42.64 | 20.81 → 19.92 |

- Ackermann uses `(8u32 << n) - 3` after an explicit `n < 13` assertion. The assertion supplies the shift proof and enforces the benchmark's input range.
- Fibonacci uses a right shift for the iteration count and a bit mask for parity. The paired loop and fused Collatz loop beat fast doubling and trailing-zero skipping, respectively, in a separate five-round screen in both profiles. [Candidate samples](records/integer-operations-screening.json)
- Collatz uses remainder in the straightforward loop and a bit mask in the fused loop. Both use shifts to halve values. The dev improvements are much larger than the observed run-to-run shifts in the unchanged workloads. The smaller release changes should be read with the raw sample spread.

Each full run passed 453 configuration/input checks plus the timed checksums. The updated run includes successful Cachegrind profiles for all 31 configurations, including the identity harness. These counts cover whole processes. The runner marked hardware cycles and retired instructions unavailable because `perf` was absent. The history also retains per-round C ratios, compile and link timings, compiler stages, machine configuration, and source hashes.

- [Before raw run](records/20261204T032845Z-0c95345f9b29.json)
- [After raw run](records/20261204T033048Z-ff64e7c0e385.json)
- [Runtime history](log.jsonl)
