# Reserving space for a million pushes

Run from the repository root on the Mac with the Linux job queue.

```sh
~/.local/bin/job run --fit --cores 2-4 --mem 6G --time 60m -- python3 perf/runtime/vec-reserve/run.py
```

Each fresh process builds and releases 32 vectors. For each seed from
0 through 31 all six programs insert a million consecutive u32 values starting
at the seed, then check length, both endpoints and a wrapping checksum
over every element. The Proverb control removes only the reservation line.
The runner warms up each executable once, shuffles the six programs
in each of 15 rounds and divides elapsed time by 32. Times include
startup, checks and release. Compilation is outside the timed interval.

Proverb LLVM release uses libc `aligned_alloc(8, 4000000)` for the reserved
buffer. Rust 1.101.0 with `-O` normally calls libc `malloc`. The Linux
linker flag `-Wl,--wrap=malloc` routes the Rust requests of that size
through [alloc.c](alloc.c) to the same `aligned_alloc` call. The adapter
checks for exactly 32 such requests per process. All use libc `free`.

The Rust binaries share [push.rs](push.rs). The runner selects one loop
at compile time with `--cfg push`, `extend`, `within` or `raw`. Only
`within` uses `RUSTC_BOOTSTRAP=1` to enable the unstable
`push_within_capacity` API for this crate. The raw loop writes each
slot before publishing the length with `set_len`.

## 2026-12-31 on the shared aarch64 Linux runner

Reserving cut the median time for Proverb's push loop by 29%.
Reserved Proverb took 2.77 times as long as the fastest Rust variant,
`extend`. Times are milliseconds per million elements including the
checksum, with the Vec implementation at `493e73fed8` (queue job 1318).

| Program | Median | Min | Max |
|---|---:|---:|---:|
| Proverb push | 0.476 | 0.430 | 0.534 |
| Proverb reserve then push | 0.336 | 0.308 | 0.393 |
| Rust try_reserve then push | 1.564 | 1.325 | 2.015 |
| Rust try_reserve then extend | 0.121 | 0.115 | 0.130 |
| Rust try_reserve then push_within_capacity | 0.125 | 0.113 | 0.148 |
| Rust try_reserve then raw write and set_len | 0.135 | 0.112 | 0.161 |

The [review](https://github.com/nikhilgarg28/proverb/pull/1174#issuecomment-8258649988)
traced the slow Rust `push` loop to a store of the length to the stack
on every iteration (`str x28, [sp, #24]`). Removing just that store in
an assembly experiment reduced the loop time from 1.19–1.26 ms to
0.26–0.33 ms on the Linux runner. The cost depends on the processor.
The unmodified loop took 0.33–0.38 ms on an Apple M5 Pro.

Proverb keeps the length, capacity and pointer in registers, checks
capacity and stores one element per iteration. The review found that
the three faster Rust loops use vector instructions to write eight
elements per iteration.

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
