# Evaluating checked code

This crate runs specialized erased Proverb on trees of values. It does
not invoke a native backend. The reference is
[TreeRun.lean](../../../lean/Proverb/CoreSpec/TreeRun.lean).

## Where checks happen

Before preparing a macro, the caller must check its source closure, including
permissions, trusted or foreign callees, opaque type parameters and the
declarations supplied by the compiler. Some of that information is gone
after erasure. Use checked Core and always specialize. This crate alone
cannot authorize macro source. The comparison tools and expression macros use it.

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
