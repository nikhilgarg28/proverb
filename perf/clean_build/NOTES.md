# Clean builds at 30,000 functions: handover, 2026-12-30

## Goal

Nikhil's targets for dev builds: a clean full build in single-digit seconds
at 30,000 functions, 100 µs of one core per non-empty line, and nearly linear
scaling with cores.

## Reproduce

From the root of the repository, with a release build of the compiler:

    cargo build --release --manifest-path compiler/Cargo.toml -p proverb-driver
    export PROVERB_SYSROOT=/tmp/sysroot
    compiler/target/release/proverb std build
    python3 perf/clean_build/mkpkg.py /tmp/n30 126 spec
    python3 perf/clean_build/clean.py compiler/target/release/proverb /tmp/n30 4

The package has 290,154 non-empty lines, 29,612 functions and 1,738 tests.
`mkpkg.py OUT 42` makes one of a third of the size.

Cache setup: the standard library is built beforehand and is not in the time.
The package's cache (`PROVERB_CACHE_DIR`) and `target/` are deleted and the
daemon is stopped before each run, so the time includes starting the daemon
and writing results to the cache. The command is
`proverb test --lib --jit --timings -j N`. The daemon peaks at about 6 GB.

These numbers are from Linux on x86-64. Only Linux has been used for the
daemon and `--jit`; neither has been tried on macOS.

## Where the time goes

Measured 2026-12-30 on a cloud machine with 4 cores, one run each, with a
compiler from branch `claude/loads-beside-specs` before its join with main.
That branch changes edits, not clean builds. Milliseconds of wall time:

| stage | 4 cores | 1 core | speedup |
|---|---|---|---|
| typecheck | 4,801 | 16,521 | 3.4 |
| chapter13-frontend (elaboration, proof search) | 5,607 | 15,219 | 2.7 |
| chapter13-check (Core check) | 4,785 | 13,765 | 2.9 |
| erase-rest (translating code no test reaches, only to check it) | 4,376 | 13,312 | 3.0 |
| expand-callbacks (closures) | 3,628 | 11,714 | 3.2 |
| test-children (running the tests) | 1,562 | 4,609 | 3.0 |
| resolve | 980 | 2,430 | 2.5 |
| erase | 551 | 1,569 | 2.8 |
| total | 27,027 | 81,559 | 3.0 |

Total CPU is 85.4 s on 4 cores and 80.7 s on 1, so about 280 µs per line.
The 25.5 s quoted before is the same package with one test selected instead
of all of them.

The cost per line grows with the package. A third of the size took about
220 µs per line on one core on 12-29. That was another compiler and another
version of the example, so treat the growth as a lead, not a measurement.

## Known, tried or ruled out

- At a third of this size the one-core profile is flat in every stage. The
  savings left there are small ones, or a larger change of design.
- Already done: #1003, #1006 and #1011 use idle cores (functions are
  elaborated while logic is admitted; constants, snapshot types and trait
  tables are on workers).
- Seconds where one core worked, at a third of the size, measured before
  #1006 and #1011: `fill_definitions` 0.47, closure rounds 0.36,
  `Env::with_inputs` in elab 0.27. All in small pieces.
- Interned names instead of text in Core: at most about 9% of iterator code,
  spread over hundreds of places. Not done.
- Building the compiler itself better: `cargo xtask tuned-build` (#1022) saves
  about 10%. Together with thin LTO it was no faster than an ordinary build.
- Ideas not tried: fusing the passes that decode bodies, deferring cache
  writes until the daemon is idle, overlapping `with_inputs` with the type
  check of bodies, one pass for `close_ev`, building `Env` lazily.

## Traps

- `sigs.fns.iter()` in a pass over declarations decodes all of std. Use
  `pending_functions()`. #1021 repaired one such pass.
- Never use `.iter().find(|d| d.name == ..)` on a table of the whole program:
  it once made a check cost the square of the package. Use `lookup::declared`.
- A new table in elab's `Env` must be named in `said!`
  (`elab/src/from_typed/said.rs`) and be extended by an edit, not replaced,
  or it goes stale in the daemon. The `random_edits` tests guard this.
- Clock speed on the cloud machine moves by up to 25% between runs. Alternate
  the two compilers, and compare compilers built from the same commit.
- Besides the tests, a change must hold the budgets of `perf/incremental.py`
  and the gate of `cargo xtask bench-gate` (5%).

## Limits set by Nikhil

- No work on LLVM in place of Cranelift, trials included, until he says so.
- No work on release builds of Proverb programs yet.
- Edits must not get slower: 10 ms per edit is a goal of its own.

## Being changed by others now

"Take over incremental compile work" keeps edit times. It is changing
`driver/src/pipeline/additions.rs`, `resolve/src/organization.rs`,
`resolve/src/lib.rs` and `types/src/live.rs` (branch
`claude/loads-beside-specs`). Next it plans to change how closure expansion
follows an edit (`driver/src/pipeline/expansion*`) and the checks at the end
of `test` (`driver/src/testing.rs`). The layout of the term store belongs to
"Redesign the term store for speed".
