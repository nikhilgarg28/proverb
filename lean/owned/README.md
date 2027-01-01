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
values in the caller. Any difference in dev or release fails the comparison.
The three source files here run unmodified first. OwnedMutations changes
their emitted Core separately and records both execution and checker results.

CI runs `python3 lean/owned-runs.py --ci` after shared agreement. It requires
all three directed programs, four fixed owned fixtures and eight programs
from seed 1004 to complete in both C profiles. A rejected or unsupported
sample fails the run. The full comparison remains available without `--ci`.

The Core checker accepts the swap of two valid drops. Its rules check
ownership, but do not prescribe the order of independent drops. The
mutation test therefore checks that the event trace reverses.

For borrowed arguments the Lean caller exports the final values of its
loaned slots alongside the result. Both interpreters use an explicit
exchange for the imported u32 swap. C only compares destructor events.
A loop that exhausts fuel on any input excludes the entire program from
the C run, since executing that input could hang the comparison.

Use --reuse --compiler-core after a full run to execute the compiler's
own Core. The script submits the same sample callers to elab --core with
their original empty destructors. OwnedCompilerMain runs each caller,
including its final cleanup, with a shared fuel budget of 100,000 steps
per program. It supplies the Core drop intrinsic and the two empty unit
contexts of compiler drop methods. External library bodies are absent
from the export and count as gaps if reached. The script checks caller
coverage and fails on ownership faults. This measures execution coverage
only. The return and destructor comparisons above remain separate.
