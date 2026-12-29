# What does one identity implementation cost?

Run `python3 spikes/blanket-cost/run.py` with the Rust toolchain for the
compiler. The runner adds a test to a temporary copy of the solver's
catalog module from HEAD. The test profile optimizes proverb-types at
level 3. Dependencies retain the workspace test profile.

## Experiment

The test constructs declarations directly after lowering. It calls
`matching::check_coherence`, builds the actual `Catalog`, then calls
`Catalog::candidates` and `matching::select`. This bypasses the explicit
ban on bare parameter receivers at declaration checking. It leaves
production checking unchanged. A deliberately overlapping identity
implementation must fail the coherence check.

Each receiver has one conversion to a different nominal type. Half
the queries require that conversion and half require identity. All
queries must succeed uniquely.

* Zero open heads gives every receiver its own identity implementation.
* One replaces those implementations with `impl<T> Borrow<T> for T`.
* The filtered variant examines the same two buckets and selects only
  the identity candidate when the receiver equals the argument. This
  shortcut is specific to this synthetic catalog.
* Eight and 32 include disjoint `Borrow<TagI<T>> for T` shapes. These
  extra declarations never win a query here. They still have to be
  considered because their receiver has no fixed outer constructor.

For each population, coherence time is the median of nine runs. Selection
time is the median of nine batches of 32,768 queries after warmup, divided
by the batch size. The permutation visits every query equally often.
The candidate count is the mean entering structural matching.

## Interpretation

With one identity head, the matcher sees two candidates regardless of
whether there are 64 or 1,024 nominal receivers. Instantiating a type
parameter still has a cost. The filter saves a match but adds comparisons.
With 32 open heads, it sees 33 candidates at each lookup. The extra work
grows with the number of open heads, even for a fixed number of queries.
The coherence checker also compares an open head with every other head.

This measures structural lookup for shallow types. It excludes source
parsing, prerequisite search, producing evidence, checking it in Core
and invalidating caches. It cannot predict the percentage change in
total compile time. A language experiment should separately measure
those costs before changing `gen.impl.no-blanket`.

## Sample on x86-64

Medians of three invocations pinned to one CPU on the #984 compiler.
Times are in nanoseconds per successful selection. The last column
measures the complete coherence pass with 1,024 receivers in microseconds.

| Shape | 64 receivers | 1,024 receivers | Coherence |
|---|---:|---:|---:|
| Explicit identities | 256 | 287 | 2,412 |
| One identity blanket | 321 | 339 | 1,700 |
| Same, with argument filter | 250 | 280 | 1,700 |
| Eight open heads | 815 | 906 | 3,087 |
| 32 open heads | 2,445 | 2,572 | 9,634 |

The filter comparison is meaningful only relative to the timing
variation. With 1,024 receivers, explicit implementations ranged from
261 to 305 ns, and the filtered identity from 254 to 288 ns. These
overlap. The case for a restriction comes from scaling the number of
open heads. The small difference between the two medians is inconclusive.
