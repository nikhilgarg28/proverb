# Owned Core execution tests

From lean/ run `python3 owned-runs.py` with Cargo and Lake on PATH. On
the queue-managed Mac use the local wrappers for this cross-tool run so
the compiler and Lean share the generated files.

```sh
JOB_LOCAL=1 python3 owned-runs.py --cargo /Users/nikhil/.local/bin/qcargo --lake /Users/nikhil/.local/bin/qlake
```

The script writes under .lake/owned. Use --reuse to repeat the C comparisons
without rebuilding the inputs, and --start and --limit to select a range of
completed programs. Regenerate after changing Lean, the sources or the generator.

The shared checker selects accepted programs. OwnedMain invokes the last
ordinary function with bounded samples of booleans, enum cases and numbered
payloads. A program counts as complete only if all sampled calls complete.
The first unsupported form accounts for each excluded program. The two Lean
executors compare return cells and termination on the same emitted body.
OwnedTests also exercises abort, nested cleanup and each named fault.

For C, each empty destructor prints a byte keyed by type and payload.
Angle brackets delimit the observation, excluding cleanup of exported
values in the caller. After the closing bracket the caller prints each
u32 and bool leaf of the result and borrowed arguments in order, using
eight hexadecimal digits encoded A through P. A semicolon terminates the
values before cleanup. Differences fail the run in either profile.
The three source files here run unmodified first. OwnedMutations changes
their emitted Core separately and records both execution and checker results.

CI runs `python3 lean/owned-runs.py --ci` after shared agreement. It requires
all three directed programs, four fixed owned fixtures, nine programs
from seed 1004 (including indexed swap) and six cases in owned-extra
(two continue loops and four exclusive calls) in both C profiles.
The compiler Core comparison adds a while loop with a wrapping counter. A rejected or unsupported
sample fails the run. The full comparison remains available without `--ci`.

The Core checker accepts the swap of two valid drops. Its rules check
ownership, but do not prescribe the order of independent drops. The
mutation test therefore checks that the event trace reverses.

For borrowed arguments the Lean caller exports the final values of its
loaned slots alongside the result. Both interpreters use an explicit
exchange for the imported u32 swap. Exclusive parameters can be moved
out of whole but must be restored on return. Shared parameters reject
moves and drops immediately.
A loop that exhausts fuel on any input excludes the entire program from
the C run, since executing that input could hang the comparison.

Use --reuse --compiler-core after a full run to execute the compiler's
own Core. The script submits the same sample callers to elab --core with
their original empty destructors. OwnedCompilerMain runs each caller,
including its final cleanup, with a shared fuel budget of 100,000 steps
per program. This comparison covers the complete destructor trace in
both C profiles, including cleanup of exported values. It links drop,
the same u32 swap, and Prim operations for u32 equality, less-than and
wrapping addition. The u32 implementation name comes from owned-compiler/counter.prvb
via elab --core. A change in the name will fail that CI case.
The script reports unsupported operations separately and fails on
ownership faults, missing callers or a trace mismatch. CI also fails
on any coverage gap in the fixed sample.
