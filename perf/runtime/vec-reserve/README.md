# Reserving space for a million pushes

Run from the repository root on the Mac with the Linux job queue.

```sh
~/.local/bin/job run --fit --cores 2-4 --mem 6G --time 60m -- python3 perf/runtime/vec-reserve/run.py
```

Each fresh process builds and releases 32 vectors, checking the length
and both endpoints of each vector. Each vector receives one million
consecutive u32 values. The Proverb control removes only the reservation
line. Rust uses `try_reserve` and passes the filled vector to `black_box`.
The runner warms up each executable once, shuffles the three programs
in each of nine rounds and divides elapsed time by 32. Times include
startup, checks and release. Compilation is outside the timed interval.

## 2026-12-31 on the shared aarch64 Linux runner

Commit `3b946ab475`, based on `b3270f6cfe`. Proverb used LLVM release.
Rust used rustc 1.101.0 with -O. Times are milliseconds per million pushes.

| Program | Median | Min | Max |
|---|---:|---:|---:|
| Proverb push | 0.367 | 0.363 | 0.377 |
| Proverb reserve then push | 0.247 | 0.243 | 0.254 |
| Rust try_reserve then push | 1.454 | 1.203 | 1.985 |

On this run reserving reduced Proverb elapsed time by about 33%. The
Rust samples varied widely. The shared host and the Rust optimizer
barrier limit what the comparison says about other workloads.

For a separate compiler measurement, the median time to type-check
`std/vec_impl.prvb` bodies was 12.536 ms before and 11.248 ms after.
Each run used one thread in the Cargo test profile, with resolution
and signatures prepared once. For each function whose signature's
source file was `vec_impl.prvb`, the probe called
`proverb_types::provisional_body` and passed its result to
`std::hint::black_box`. The median excludes one warmup and covers
nine passes. It excludes elaboration and Core proof checking. The
two revisions ran in separate jobs, so this does not establish a
compiler speedup.
