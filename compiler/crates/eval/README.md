# Evaluating checked code

This crate runs specialized erased Proverb on trees of values. It does
not invoke a native backend. The reference is
[TreeRun.lean](../../../lean/Proverb/CoreSpec/TreeRun.lean).

## Where checks happen

Before preparing a macro, the caller must check its source closure, including
permissions, trusted or foreign callees, opaque type parameters and the
declarations supplied by the compiler. Some of that information is gone
after erasure. Use checked Core and always specialize. This crate alone
cannot authorize macro source. It is currently used by the comparison tools.

Call `Prepared::new` once for a checked entry. Resolve supplied operations
by declaration identity and translate them to the indices of this erased
program. Admission examines every branch, directly called function, function
address and referenced static initializer. It rejects unknown bodyless
functions, foreign bodies, raw memory operations and representations used
by shared generic code. A pointer cast to its own type preserves the place.
The erased program is immutable for the lifetime of the prepared entry.

A compiler worker with the usual large stack can share the prepared entry
and call `evaluate` repeatedly. The program layouts, per-type local storage
counts, parameter modes and initialized statics are computed once. Each
call starts with its own copy of the statics, fresh locals, three counters
and a host for this use. An indirect call outside the admitted set fails
even if a host handed back the function address. Drop the entry when its
checked dependencies, target, supplied identities or erasure change.

## Checks

Run from `compiler/`.

```sh
cargo test --locked -p proverb-eval
(cd ../lean && lake build core-run)
cargo xtask diff-run --core
```

The runtime comparison also runs ordinary programs that use operations
outside the compile-time language. It uses the test harness entry point
`run_main_counted`. This tests the executed path and does not authorize a
macro. For specialized erasure it compares the ordinary outcome, charges
for completed runs and three runs with a tight bound each. A refusal for
an unsupported memory operation must name the same operation in both
interpreters. It remains subject to the normal erasure and backend checks.

The standalone tests also exercise preparation, a failure followed by
reuse, the three bounds immediately below and at the required resources,
and 32-bit and 64-bit targets. Host operations that create code fragments
still need a language decision about resource charges. No generated
declaration or proof can be admitted just by evaluating a value here.
