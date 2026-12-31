# Reserving space for a million pushes

Run from the repository root on the Mac with the Linux job queue.

```sh
~/.local/bin/job run --fit --cores 2-4 --mem 6G --time 60m -- python3 perf/runtime/vec-reserve/run.py
```

Each fresh process builds and releases 32 vectors. For each seed from
0 through 31 both programs push a million consecutive u32 values starting
at the seed, then check length, both endpoints and a wrapping checksum
over every element. The Proverb control removes only the reservation line.
The runner warms up each executable once, shuffles the three programs
in each of nine rounds and divides elapsed time by 32. Times include
startup, checks and release. Compilation is outside the timed interval.

Proverb LLVM release uses libc `aligned_alloc(8, 4000000)` for the reserved
buffer. Rust 1.101.0 with `-O` normally calls libc `malloc`. The Linux
linker flag `-Wl,--wrap=malloc` routes the Rust requests of that size
through [alloc.c](alloc.c) to the same `aligned_alloc` call. The adapter
checks for exactly 32 such requests per process. Both use libc `free`.

## 2026-12-31 on the shared aarch64 Linux runner

Milliseconds per million pushes including the checksum, with the Vec
implementation at `493e73fed8`.

| Program | Median | Min | Max |
|---|---:|---:|---:|
| Proverb push | 0.433 | 0.425 | 0.449 |
| Proverb reserve then push | 0.313 | 0.307 | 0.424 |
| Rust try_reserve then push | 1.550 | 1.257 | 1.905 |

Reserving reduced Proverb elapsed time by about 28% in this run. Both
optimized loops store each element. Proverb keeps vector metadata in
registers. Rust reloads the pointer and capacity and writes the length
on the stack each iteration. The effect of those instructions was not
isolated, and the shared host showed substantial timing variation.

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
