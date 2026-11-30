# Compile time

- **Status:** proposed

The owner's requirement: Proverb compiles much faster than equivalent Rust
and is comparable to C and Go, and the compiler is built for that from the
start, with every stage parallel and measured. This record proposes how.

## Why it is reachable

The causes of slow compilation elsewhere are things the language does not
have or the specification already rules out.

| Cause | Proverb |
|---|---|
| Generic code compiled again in every user | A development build passes interface dictionaries; a generic function is compiled once |
| Macros that run before anything else | None |
| Facts about an item inferred from its body | Everything another item depends on is in the declaration (`mod.declaration.complete`) |
| A solver for implementations and inference across items | Resolution is a lookup |
| Headers read again by every file | A package has one signature, made from declarations alone (`mod.signature`) |

Two costs are particular to Proverb and are where the risk is: checking
proofs, and the C compiler when the backend emits C.

## Structure

**The unit of work is the item.** After declarations are read, each
function is elaborated, checked and compiled independently of every other
function's body. Every stage after declarations runs on a pool of worker
threads over items; no stage holds a lock across an item.

| Stage | Parallel over | Sequential part |
|---|---|---|
| Parse | Files | None |
| Resolve and collect declarations | Files, then a merge | The merge of a package's names |
| Type-check, elaborate, check | Items | None |
| Erase, generate | Items | Writing the output |
| C compilation, when C is emitted | Output files | Linking |

**Nothing is recomputed that has not changed.** An item's results are
stored under a hash of its text and of the declarations it uses. A change
to a body rechecks that body. A package's dependents start when its
signature exists, not when its bodies are checked.

**Proofs are found once.** Proof search runs in the elaborator and its
result is stored; later builds check the stored term and search nothing.
Search is bounded and never calls an external solver, so its cost is
predictable.

**A development build does not need a C compiler in the loop.** With C as
the only backend, build time is at least the time to compile the emitted
C. A direct code generator for development builds is the route to Go's
range; the C backend remains for release builds and for porting. The
specification already assumes neither.

## Representation

- Names, terms and types are interned: comparison is of identifiers, and a
  term is built once. The checker compares terms constantly.
- State is not copied. The checker's symbolic state is changed in place,
  with a log to undo to a branch point.
- Data is stored in arrays indexed by identifiers, not in linked
  structures, and allocated in per-item arenas that are freed whole.
- A stage's output is immutable once produced, so workers share it without
  locks.

## Measurement

**A log that runs with the repository.** `cargo xtask bench` compiles a
fixed set of programs and appends one line per run to `perf/log.jsonl`:
the commit, the date, the machine, and for each program and stage the
wall time, the items and statements per second, the peak memory, and the
speed-up from one thread to all. The set includes generated programs of a
few sizes, so that growth worse than linear shows.

**A gate that does not flap.** Wall time on shared machines is noisy.
Continuous integration compares instruction counts, which are stable from
run to run, and fails on a regression past a threshold. Wall time is
logged for reading, not gated.

**Budgets.** Each stage gets a budget in items per second per thread once
there is a first measurement to set it from. A change that misses a budget
says so and why.

## Decisions

| # | Decision | Recommendation |
|---|---|---|
| T1 | The item is the unit of parallel work in every stage after declarations | Yes |
| T2 | Interned terms and types, state changed in place, per-item arenas, from the first stage that is not a mirror of the model | Yes |
| T3 | `cargo xtask bench` with a committed log, and an instruction-count gate in continuous integration | Yes |
| T4 | The compiler's core checker is rewritten for speed now, keeping the comparison with the model as the test that it means the same | Yes: the present one copies its state at every statement, and more code will soon be written in its image |
| T5 | A direct code generator for development builds, after the C backend works | Yes, as the plan; when is a later decision |
