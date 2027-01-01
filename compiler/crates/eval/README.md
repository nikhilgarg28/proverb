# Evaluating checked code

This crate runs erased code on values that are trees, inside the compiler
and with no native backend. Its reference is
[TreeRun.lean](../../../lean/Proverb/CoreSpec/TreeRun.lean). Nothing in the
compiler calls it yet: `cargo xtask diff-run` compares it with the model and
with compiled programs.

## Use

Erase the checked Core with `Specialization::AlwaysSpecialize`. Permissions,
`trusted` declarations and proofs are gone after erasure, so the caller must
decide before it whether code may run at compile time. This crate can't.

`Prepared::new` admits one entry and everything it can reach, in every
branch. It refuses foreign functions, functions without a body that the
caller doesn't supply, atomic steps, allocation and raw memory operations.
`Prepared::evaluate` then runs the entry, any number of times. Each run has
fresh locals, its own copy of the statics and its own bounds on steps, bytes
and nested calls. Run it on a worker with the compiler's usual large stack.

The result may hold unwritten storage and addresses of locals. The caller
must refuse them, as `Prepared::evaluate` says.

`Prepared::new` computes the layouts and statics of the whole program, and
each run copies all statics. A caller with many entries should share that
work first.

## Checks

From `compiler/`:

```sh
cargo test --locked -p proverb-eval
cargo test --locked -p proverb-testkit --test compile_time_runs
(cd ../lean && lake build core-run)
cargo xtask diff-run
```

`diff-run` compares the outcome of each specialized program, the steps, bytes
and calls that it used, and three runs with one tight bound each. Where the
evaluator refuses a memory operation, the model must refuse the same one.
