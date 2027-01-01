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
payloads. Each sampled call has its own fuel budget.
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
from seed 1004 (including indexed swap) and eight cases in owned-extra
(two partial enum patterns, two continue loops and four exclusive calls) in both C profiles.
The compiler Core comparison adds a while loop with a bounded counter. A rejected or unsupported
sample fails the run. The full comparison remains available without `--ci`.

The Core checker accepts the swap of two valid drops. Its rules check
ownership, but do not prescribe the order of independent drops. The
mutation test therefore checks that the event trace reverses.

For borrowed arguments the Lean caller exports the final values of its
loaned slots alongside the result. Both interpreters use an explicit
exchange for the imported u32 swap. Exclusive parameters can be moved
out of whole but must be restored on return. Shared parameters reject
moves and drops immediately.
Only inputs that exhaust fuel are omitted from the C run, since executing
them could hang the comparison. The fixed CI sample permits no exclusions.

Use --reuse --compiler-core after a full run to execute the compiler's
own Core. The script submits the same sample callers to elab --core with
their original empty destructors. OwnedCompilerMain runs each caller,
including its final cleanup, with a shared fuel budget of 100,000 steps
per program. This comparison covers the complete destructor trace in
both C profiles, including cleanup of exported values. It links drop,
the same u32 swap, and Prim operations for u32 equality, less-than and
proved addition. The bounded counter uses the stable `$add.proved.u32.u32`
primitive so edits to standard library methods cannot change its name.
The script reports unsupported operations separately and fails on
ownership faults, missing callers or a trace mismatch. CI also fails
on any coverage gap in the fixed sample.

## Planned safety theorem

For a closed monomorphic program P in the owned fragment, start a checked entry body in a heap realizing its entry state, with fresh, disjoint allocations, exactly one live owner per obligation and empty call and target stacks. Require the same declaration environment for the rules and machine, well-formed data and glue, satisfied entry assumptions, and a declarative `Checks` derivation for each reachable body, including destructors. Include partial moves, owned calls, joins, jumps, loops, continue and break. Exclude loans, statics, indirect calls and unsupported operations. Treat destructor self as the machine’s transferred value with its own debt removed. Assume sound ghost reasoning for branch facts, bounds and absurdity, and the specified primitive behavior.

For every such initial machine m, fuel k and failure f, `Owned.run P m k ≠ .ok (.stuck f)`. Strengthen this with progress for the supported fragment so the only allowed coverage error is fuel exhaustion. Return, explicit abort and divergence are possible. No claim about drop order or termination.

This excludes reads of moved, dropped or empty storage, dropping moved values, double drop, lost linear or missing drop obligations, duplicate owners, bad projection/tag, freed storage and reaching absurd. The five loan faults are unreachable by fragment restriction.

The plan uses `Checks` directly. Executable checker success would need a separate bridge. Relate local contents (whole, opened, moved) to trees and tombstones, track obligations also in suspended frames and pending glue, and prove one-step preservation plus progress. Use place/operand and rvalue judgments, writes, discardability at clear/end/return, and typed continuations at calls.

The riskiest lemma shows that `Arrives` at a saved target plus its `Enters` derivation reestablishes the target invariant on the *same heap*. Reconcile listed values and logical arguments, moved and shaped fields, and unavailable plain locals without losing an obligation. A continue retains the head. A break switches to its distinct exit state. Induct on finite steps, avoiding recursion on loop syntax.

Estimate 4,000–7,000 Lean lines, roughly half for stores, places and obligations, the rest for control, calls, glue and progress. This excludes proving the logic and checker bridges.

## Mutation trial

Run `owned-mutants.py` with the same --cargo and --lake options after
`owned-runs.py --reuse --compiler-core`. The manifest must describe the
current compiler, library and corpus. Use `--seed N` to select one edit per
available category per module and the kernel sample. The default is
1004. A separate stream chooses the two edits below so the original
categories keep their previous choices. Each module has an unmodified control.
The extra directed edits cover faults rarely reachable by substituting
an existing operand. No mutated program is compiled to C.

The copy-and-drop edit copies the owner into a fresh local before a
drop, then drops the copy into a fresh unit local and ends both locals.
The original drop still runs. The double assignment repeats a right
side without moves or exclusive arguments, writing the same place.

The Rust test checks every exported program against the stamped library.
The full trial replays the Lean proof library and checks one body per
edit category, plus a control. CI runs the smaller fixed caller set
through Rust and the ownership machine. Each caller contains all sampled
calls and stops on a fault or after 10,000 steps. Fuel exhaustion is
reported separately from completion. A rejection with a clean execution
need not be an error because the rules cover unexecuted branches too.

The files in `.lake/owned/mutants` use the same order. Row i in
cases.json identifies the edit and body, line i of inputs.jsonl is the
corresponding portable program, rules.txt gives the Rust verdict and
outcomes.txt records execution. The sample and its verdicts are in
selected.json and kernel.json. An accepted fault fails the trial.

## Linear enum trial

Run these in order with the same --cargo and --lake options as above.
The separate directory is .lake/owned-linear.

```sh
python3 owned-runs.py --linear --batch 10
python3 owned-runs.py --linear --batch 10 --reuse --compiler-core
python3 owned-mutants.py --linear
```

Seed 1004 produces 2,000 distinct functions. The entry takes two
linear values separately or in a tuple, chooses different sequences
of transfers, matches and helper calls on the two paths, and drops a
numbered guard. The caller checks the result and a shared u32 as well
as the destructor trace. The trial requires a completed run for every
case. The compiler Core run adds the existing counter control.

Seat has only plain payloads. Binding its number consumes even the
named Stand alternative (RFC 0235). Mix holds a Seat on one alternative.
Both enums are explicitly linear, so even an empty alternative does
not excuse abandoning the whole value (RFC 0238). The source reader
checks remaining whole leaves at scope exit. It still excludes generic
options, wildcard fallback arms and copying out of a mixed enum while
preserving the original. The mixed rejection fixture reports that last
gap by name. Five other rejection fixtures check unused values, an
unconsumed tuple element, consumption on only one path, ignored payloads
and a second use on the empty alternative.

The linear trial repeats the shared clear and linear abandonment edits
in each eligible called entry. A tuple parameter alone does not count
as a directly named linear parameter for the abandonment edit.
