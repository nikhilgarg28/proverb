# Evaluating checked code

This crate runs specialized erased code on trees. Its reference is
[TreeRun.lean](../../../lean/Proverb/CoreSpec/TreeRun.lean). Elaboration runs each
made initializer after checking its inputs. The final core check validates
the resulting static data independently.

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

## Use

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
cargo test --locked -p proverb-testkit --test compile_time_runs
(cd ../lean && lake build core-run)
cargo xtask diff-run --core
```

The comparison checks whole trees, costs of completed returns and three
tight budgets. It checks the prepared path against the direct run on
admitted programs. The direct path and Lean must agree on each refused
operation. A separate aggregate entry exercises shapes the scalar backend
harness cannot observe.
