# Evaluating checked code

This crate runs specialized erased code on trees. Its reference is
[TreeRun.lean](../../../lean/Proverb/CoreSpec/TreeRun.lean). No compiler
stage uses the evaluator yet.

## Contract

Callers that accept a result as data rely on the
[`trusted.evaluator` contract](../../../design/TRUST.md) of RFC 0243.

> If the compiler says that `f` returned some bytes, the following
> holds on every machine that the target allows, and for every placement
> of statics and functions in memory. The program with all statics in place,
> started at `f` with no permission but `&Abort`, has a run by the rules
> of chapter 13 that returns those bytes. Each `run` inside it stands
> for a call.

This crate alone cannot establish the whole contract. Check permissions,
proofs, dependencies and supplied function identities before erasure.
Erase checked Core with `Specialization::AlwaysSpecialize`. The caller may
supply only functions on the closed list in `core.check.run`, identified
by their resolved indices. Their implementations must be deterministic
and bounded. Never supply a CPU feature query such as `has_avx2`. For a
closed entry, pass no arguments. A caller accepting bytes must validate
the result shape, reject local addresses and check that every unwritten
part is allowed by the type.

## Where checks happen

`Prepared::new` checks the entry and follows direct calls and static references
even in untaken branches. It rejects writable statics (including cells),
atomic steps, allocation, foreign calls, address comparisons, conversions
between addresses and numbers, and raw memory operations. Target layout
queries include the offset of a field. A slice can give a pointer to
its first element without changing the element type. Extracting an
address as a number, tagging a pointer, clearing its bits and copying
bytes between representations are refused.

Taking a function address, including in a
static, leaves its body out. A call through that address stops unless
the target is already admitted.

`Prepared::evaluate` uses a fresh worker and store. References carry
monotonic cell identities so the reuse of a stack slot cannot revive a
pointer. The direct `run` helpers exercise executed paths for differential
tests and bypass admission. Do not use them to accept a constant.

## Bounds

Every container, tag-only variant, unit and scalar counts as one node
plus its children. Copies and repeats pay for the entire tree before
allocation. Calls and loop turns cost one step each. Scalar reads are free. A shared argument copied for a supplied function
costs the same as a read.

Reserve 64 bytes per possible node in the statics and live frames,
including the largest payload of each enum. These are portable evaluation
units. Process memory also includes the IR, layouts, worker stack, allocator
overhead and temporary values. Preparation checks the default limit before
building any static. Each evaluation checks its own budget before copying
the statics. Only reached statics and types contribute to the limits.

In addition to the call budget, the evaluator limits live statement
nesting across calls to 16,384 and aggregate depth to 256. Reaching a
nesting limit stops the run with a depth error.

## Checks

From `compiler/` run

```sh
cargo test --locked -p proverb-eval
(cd ../lean && lake build core-run)
cargo xtask diff-run --core
```

The comparison checks whole trees, costs of completed returns and three
tight budgets. It checks the prepared path against the direct run on
admitted programs. The direct path and Lean must agree on each refused
operation. A separate aggregate entry exercises shapes the scalar backend
harness cannot observe.

## Expression-only helpers

`expressions::Expressions` accepts exact typed quote constructors as
bodyless functions. The caller must have checked the signature and the
typed holes and proved the compile-time code before preparing it. The
host can only return an input or the result of an earlier quote. It
retains a compact graph of references for one invocation. Each copy
still charges the logical tree size used by the prototype, subject to the
open resource decision. These charges do not measure host memory use.

`proverb_typed::place::compose_expression` follows the reachable splices
of this graph into a single fixed template, with a work budget for
output size. Cache the template for the checked dependencies of this
entry, then place it with the normal per-use checks. A Boolean constant
can select a branch. A Boolean expression handle remains opaque.

`Expressions::new` takes ownership of the erased program and registers
its constructors once. The first successful `entry` request computes
layouts, shapes and initial statics for that program. Each requested entry
checks and retains its own reachable set, including failed checks. Multiple
inputs to the same entry can reuse this work. There is no cross-revision
lookup by function name. The source checker supplies a fresh program when
the inputs to erasure change.

Run `cargo test --locked -p xtask macro_tests` from `compiler/`. The
first test supplies the split into helper code and typed holes explicitly.
It checks both programs through Core. A caller observing exactly four
effects returns 14. Substituting the intermediate result runs only two
effects and returns 99. The source tests below it exercise splitting,
parallel and serial export, and first-use sharing. Test the driver,
incremental invalidation and the native backend separately.
