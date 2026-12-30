# RFC 0212 Option match baseline

From the repository root on the Mac:

```sh
python3 perf/runtime/option-match/run.py > option-match-results.json
```

The runner uses local `qcargo run --release -p proverb-driver` for the compiler.
`--proverb /path/to/proverb` selects an already built compiler. Both profiles
use Cranelift by default. Proverb dev shares the generic body. Proverb release
specializes it and changes the optimization setting and proof pass count.
The two profiles provide separate baselines for comparison with later milestones.
Cranelift IR confirmed that all three dev entries call the same two-argument
body (type record and value address), and each release entry calls its own
one-argument body.

Each entry constructs an `Option` and calls the same generic `is_some` function.
The existing C harness checks both variants and the timed checksum. Its loop
cycles through inputs 7, 6, 5, 4. For `bool`, this exercises `Some(true)`,
`Some(false)`, and `None`. Times include dispatch through the C adapter,
construction, the matching call and the harness loop. There is no LTO.

## Main on 2026-12-30

Compiler commit `b264a5bb4ccb970ad4d6acea5e50466ea126a5de`. Apple M5 Pro Mac mini
(Mac17,16, 18 cores, 64 GB), macOS 27.3.1 (26C91), arm64, Rust 1.101.0,
Cranelift 0.138.0, Apple clang 21.0.0. Both profiles ran on this shared host
without CPU pinning. [Raw samples](baseline.json) contain the nine shuffled
rounds of 50 million calls per configuration, each following a two-million-call
warmup. Each row is median (minimum–maximum) in ns per call.

| Payload | Dev, shared | Release, specialized |
|---|---:|---:|
| `Ptr<u8>` | 18.15 (17.64–19.18) | 3.36 (3.17–3.64) |
| `u32` | 19.08 (17.99–20.01) | 3.59 (3.38–3.79) |
| `bool` | 19.15 (18.41–20.09) | 3.59 (3.43–3.83) |

Five fresh object builds per profile, interleaved with `--no-cache` and
the standard-library setup warmed by the layout probe. Compile time is the
driver's `total_ms`, excluding Cargo invocation and the harness link. Code
size is the Mach-O `__TEXT` segment as reported by `size`. Both byte counts
were identical in each of the five builds.

| Profile | Compile ms, median (min–max) | Object bytes | `__TEXT` bytes |
|---|---:|---:|---:|
| dev | 96.00 (93.67–102.54) | 6,064 | 3,362 |
| release | 96.80 (94.10–117.17) | 2,872 | 1,542 |

Runtime max–min spreads were 8–15% of the medians. Release compile time had
a 23.1 ms spread across five builds. Raw samples include the slow runs.

## Type layouts

Each source probe ran once per profile on the same Mac and backend. Both
profiles returned the same size/alignment in bytes. The source frontend on
main rejects the name `Static` (P0100). For that row, the size and alignment
intrinsics from the generated Chapter 13 composite-layout fixture were
instantiated at `GOpt<Static<[u8]>>` in a scratch copy of Core. Cranelift object
disassembly returned 24 and 8 in both profiles, one build per profile. RFC columns are predictions
from the rule and its Python model. They include the declared `NonZero`
spare value, which the build plan implements in milestone 3.

| Type | Main | RFC step 1 | RFC step 2 |
|---|---:|---:|---:|
| `Option<bool>` | 8/4 | 1/1 | 1/1 |
| Three-name enum | 4/4 | 1/1 | 1/1 |
| `Option<u8>` | 8/4 | 2/1 | 2/1 |
| `Option<char>` | 8/4 | 4/4 | 4/4 |
| `Option<NonZero<u32>>` | 8/4 | 4/4 | 4/4 |
| `Option<NonZero<u64>>` | 16/8 | 8/8 | 8/8 |
| `Option<Static<[u8]>>` | 24/8 (Core probe) | 16/8 | 16/8 |
| `Event` | 12/4 | 8/4 | 8/4 |
| `Result<u32, Never>` | 8/4 | 4/4 | 4/4 |
| `Padded` | 12/4 | 12/4 | 8/4 |
| `Option<Ptr<u8>>` | 8/8 | 8/8 | 8/8 |
| `Option<u32>` | 8/4 | 8/4 | 8/4 |

## Instruction gate

`qcargo xtask bench-gate --base origin/main` queued as Linux job 465.
The Mac benchmark does not use Valgrind. For reference, the prior
[PR #651 CI gate](https://github.com/nikhilgarg28/proverb/actions/runs/52784150990/job/163381860422)
ran once on GitHub-hosted x86-64 Ubuntu 24.04 with Callgrind. These are
historical counts for synthetic merge `2000417adf41a625b77181d507b52035ec3b43e6`
against `de6c439a10cc0e66d008fa343fe5e097daeb9beb`. Its tree differs from the
main snapshot measured here. The CI comparison passed with the following counts.

| Workload | CI base instructions | CI checkout instructions | Change |
|---|---:|---:|---:|
| small | 239,447,847 | 239,463,654 | +0.01% |
| long | 775,639,366 | 775,961,959 | +0.04% |
| source | 385,939,237 | 386,006,052 | +0.02% |
| package | 7,822,000,730 | 7,820,966,866 | −0.01% |
| types | 39,254,007,942 | 39,264,292,745 | +0.03% |
| elab | 1,186,370,816 | 1,184,457,707 | −0.16% |
| fill | 175,356,309 | 175,365,116 | +0.01% |
| std/line | 519,830 | 520,415 | +0.11% |
