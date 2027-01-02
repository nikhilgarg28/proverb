# Examples and proof tooling roadmap

[Inventory and reproductions](PAPERCUTS.md) · [Checked clients](PROGRAMS.md#reading-the-specs) · [Compiler budgets](../perf/README.md#the-gate)

## Review map

Each new language feature gets one design PR and one build PR. Group
fixes to existing behavior, diagnostics, tests and small library
improvements in [#973][polish]. Put each fix and its failing control
in a focused commit. The examples and this plan stay in [#952][examples].
A proposed RFC still needs an owner decision. A draft build can establish
a reference test today without enabling the proposed language rule.

| Work | Design | Build | First useful result |
|---|---|---|---|
| One checked logical projection | [RFC 0186, #989][project] | [#993][project-build] · draft | Exercise `Project::projection`, its injectivity proof and one-step use at list arguments, methods and indices. |
| Logical structure equality | [RFC 0188, #988][ext] | [#991][ext-build] · draft | Assemble a checked equality from direct field equations. Resolve the scope of RFC 0104 before changing plain records. |
| Logical list bounds | [`logic.fn.model`](../spec/05-logic.md) | [#973][polish] and [#985][bounds] | Remove redundant `Copy` bounds, including 23 signatures that must match the spec. |
| Slice snapshots and range proofs | [RFC 0181, #962][slices] | [#971][slice-build] · draft | The [three free calls](ranges/README.md#taking-the-lemmas-from-std) checked from std in the tree, LZ4 and allocator. The two conversions preserve exact elements. |
| Logical range indexing | [RFC 0189, #995][ranges-rfc] | [#996][ranges-build] · draft | Explicit calls check the proposed obligations. Resolve [nested call growth][range-cost] before enabling brackets. |
| Methods on proof receivers | [RFC 0182, #970][methods] | [#972][method-build] · draft | Free-lemma clients in two packages, including loss of a public lemma. Next, check the method form against the same obligations. |
| Proof argument inference | [Existing RFC 0088, #317][inference] | [Build #974][inference-build] · draft, with small fixes in [#973][polish] | Nested results, named facts, block tails and proof fields now compose. [The decoder](lz4/inferred.patch) uses one named guarantee in both arms and infers both intermediate proofs. |
| Mutable slice lengths | [RFC 0176, #940][len] | [#943][len-build] | [LZ4 retest](lz4/DIARY.md#which-length-proofs-can-go-away) replaced both mutable loop witnesses with one local fact. The signature still needs a bound. Removing the last fact took 187 seconds to fail. |

## Delivery order

1. Get the open branches green and keep the stack consistent.
2. Finish proof argument inference.
3. Validate projections, logical structure equality and lists together.
4. Finish slice composition, sublists and logical indexing.
5. Strengthen the five public specifications.
6. Evaluate first-class proof tests and specification mutation.
7. Build methods on proofs using the laws the examples actually need.
8. Continue the [program collection](PROGRAMS.md#the-50-programs).

### 1. Get the open branches green

Check the logical parameter example against `logic.fn.model`. A logical
type parameter can appear by value. A bare runtime parameter still
fails with P0225. Format the affected foundation and std sources, check
the recorded elaboration gaps and run CI on each dependent branch.
Resolve duplicate RFC numbers and link each build to its proposal.

The [combined PR][polish] carries the 20 reports and the existing fixes
for checked integer addition, zero-length array repeats, `?` under an
unrelated bound, full-slice captures, source names in failed strategies
and proof spelling. It also addresses bare `@p` alongside `@P(x)` and reuses the types of
checked field selections in named proof arguments. The byte string fix
uses immutable arrays for shared byte slices, including embedded zeroes
and bytes above 127. The [hash map witness](hashmap/DIARY.md#packaging-the-probe-witness)
now checks with the same private helpers as the existential version.
Keep successful, rejected and runtime controls together. The [pointer-width checks](lz4/DIARY.md#checking-addition-at-both-pointer-widths)
caught a 64-bit maximum in the unsigned bodies shared with [#893][numeric]
at `c29de3327`. Keep the `overflowing_add` implementation in [#973][polish]
when combining those branches. Signed overflow still has separate tests.
The pending-body tests use signed `checked_sub`.

For remaining work, use the following queues. Group these tasks in the relevant PR. If a fix needs a new semantic rule,
move that decision and its tests to a feature pair before enabling it.

### 2. Make proof results compose

[The draft build][inference-build] now checks the four abbreviated
forms in the [inventory](PAPERCUTS.md#where-a-proof-gets-its-arguments).
It looks up bindings by declaration, reads the signature of a selected
call or field and resolves type bounds. Runtime proofs carry the values
captured when the facts were established.

One client exposed a gap that `exact(h)` alone missed. Two calls give
`original === middle` and `middle === last`. The type of
`trans(first, second)` only mentions the endpoints. The checker has to
read the proofs to recover `middle`. A [two-package test](https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/compiler/crates/driver/tests/proof_arguments.rs)
now checks the abbreviated call and rejects either a different input to
the second operation or an intervening write. It also weakens the
library contract, makes a field private and restores both packages in
the same cache.

[Conditional evidence in the decoder](lz4/DIARY.md#using-the-same-guarantee-in-both-arms)
now works on the draft. The kernel checks a transport along the
constructor equation for the matched result. Taking another guarantee,
overwriting the result or mutating the output all fail. The [shorter version](lz4/DIARY.md#removing-both-intermediate-proof-types)
also checks with `let all = read(room);` and `let copy = right(all);`.
The compiler preserves the written arity of the right conjunct, so
an explicit premise still requires a proof. [The closure fix](https://github.com/nikhilgarg28/proverb/blob/codex/example-polish/issues/proof-closure-arithmetic.md)
in [#973][polish] takes the type of an arithmetic index from the immediate
quantifier in a binding, function result or constructor.

A separate test recovers 16
distinct logical parameters for a lemma whose result just says `true`.
A [width experiment][inference-build] showed that declaring a lemma
alone could cost almost as much as declaring and calling it. Indexing
names once per signature cut the measured work for a 128-parameter
declaration from 1,008 million to 251 million debug instructions. This
count covers typed output and elaboration. Measure final checking
separately and retain explicit arguments as the control.

[The decision record](../issues/proof-argument-inference.md) settles the
phase for matching and the obligation when two arguments disagree.
Q1 and Q3 remain open. The draft uses written claims and leaves ordinary
arity unchanged. Keep explicit arguments available and avoid following
unannotated initializers recursively.

### 3. Validate projections, structure equality and lists

Use `List<T>` in public signatures. On [#993][project-build], write
`snap!(s).len()` and `snap!(s)[i]` for a slice snapshot. The snapshot
retains its machine-size bound and yields `Snap<T>` at a valid index.
A logical model may forget fields that a copy proof has to preserve.
In a function returning the size of a `List<Snap<u8>>`, `xs.len()`,
`len(xs)` and `length(xs)` produced byte-for-byte identical output
from `proverb elab --core`. For a `Snap<[u8]>`, `s.len()` and
`snapshots(s).len()` also produced identical output. Existing
`read_at` contracts work without a conversion proof. See the [allocator bound](allocators/DIARY.md#using-one-list-length)
and the [map local](hashmap/DIARY.md#inferring-the-length-of-a-snapshot)
for why a test inside a proof was insufficient.

In copies of the five packages I replaced 226 calls in `src/` and
seven in `tests/`. For example, the split contract now states
`cut + final!(right).len() === snap!(page).len()`. I left the
element reads alone. The resulting libraries all passed
`proverb check --lib --deny-warnings` on the projection draft.
On a second pass with `--verify-incremental` all five agreed with a
fresh check. The incremental paths reused 127 of 127 typed bodies.
This saves type checking work. It does not imply the kernel skipped
their proofs. The [scenario check](check_scenarios.py) counted the same
nine proof replacements before and after the change. All 37 tests
passed across the five packages. I compared the complete output of
`proverb elab --lib --core` for each library with that from its
unchanged copy using the same driver. All five pairs were byte-for-byte
identical, including LZ4's loop and the allocator's mutable slice proofs.
So the kernel sees the same program. Parsing, type checking and lowering
can still cost different amounts. The examples still use the original
spelling so they can run on main until the draft lands.

On a local build combining the drafts, a bounded list's projection
law checked both with an explicit substitution and with the proposed
field rule. Adding a second data field or withholding the equality of
the stored lists made the proof fail. A call to `s.subrange(lo, hi)`
on a slice snapshot agreed with the same call on its explicit list.
With `--verify-incremental`, the warm check reused all 21 typed bodies.
Changing `i < x.len()` to `i <= x.len()` recomputed five bodies and
failed at the read. Restoring the bound reused all 21.

I also compared a generic `A: Project<Target = List<Nat>>` with a
slice snapshot. Each reader used a length bound and a bracket read.
Half used each receiver type. The controls wrote both projections
explicitly. At 16, 32 and 64 functions the two Core outputs at each
size were identical. Every unchanged check reused all typed bodies
and every single reader edit recomputed one. Four alternating pairs
per size after warmup gave median fresh type-check deltas of −52, +9
and −4 ms with the debug driver. All three ranges crossed zero. See
[the measurements][project-build] for the spread. Keep each
conversion to one checked step.

### 4. Finish slice composition, sublists and logical indexing

**RFC 0181.** The [local library trial](ranges/README.md) now covers
all three clients. Each rejected both a data error and an invalid proof.
The 20 integration tests passed and the three entry points emitted the
same C bytes as before. The tree benefits most. For a single untouched
tag in the allocator, the pointwise contract is easier to consume.

The [std retest](ranges/README.md#taking-the-lemmas-from-std) passed
all 20 tests and reused 55 of 55 typed bodies unchanged. The earlier
`subrange` method is now `sublist`. It returns a `List`, so another
selection needs no new type or trait. Transitivity and congruence
operate on ordinary equality of sublists. Two clipped intervals can
be equal even if neither requested span fits. The library proves both
conversions and requires both bounds to recover a complete `RangeEq`.
The caller still needs a separate recurrence for overlapping matches.
The [bracket retest](ranges/README.md#reading-the-resulting-equality)
also passed all 20 tests. Existing `read_at` clients needed two
conversions per call of `at`.

**RFC 0189.** The [design][ranges-rfc] keeps `get` reserved and uses
`s[i..j]` for a selection that must fit. This is a proposal.
The [reference build][ranges-build] exercises five rejected edits
including an unused prefix and a bound on the wrong list. The
[depth test][range-cost] caught a problem before introducing new
syntax. At 16 nested calls the printed Core grew to 47 MB. Naming
each value brought that down to 72 KB but checking time still grew
too fast. Measure term size, time to build the term and time to check
it separately. A direct expansion into nested proof calls is unsuitable.

On #973 the [named series][range-cost] now reaches 64 calls in
113,676 bytes. The test in #996 caught the change back to nested
expressions. The 8, 32 and 64 cases rejected the wrong bound in
the final call and passed when restored. The combined build checked
a reference client with `.len()` throughout and `X: Logical` alone.

For both builds, check whether the lowering requires any change to the
core model. Model new semantics in Lean first if needed. If ordinary
lowering suffices, compare its checked terms against the reference calls.
The reference tests already exercise a real package boundary. Repeat
them with each new form before marking its build ready.

| Downstream client on `6537054ed` | Unchanged bodies reused | After changing only the body of `at` | Rejected edits |
|---|---:|---:|---|
| [Range composition](https://github.com/nikhilgarg28/proverb/blob/9b8cba7aa/compiler/crates/driver/tests/slice_proof_calls.rs#L67) | 9/9 | 8/9 | Wrong middle offset P0312, private `compose` P0103 |
| [Sorted lower bound](https://github.com/nikhilgarg28/proverb/blob/bcfcf4963/compiler/crates/driver/tests/proof_method_calls.rs#L55) | 4/4 | 3/4 | Non-strict left side P0312, private `prefix_lt` P0103 |

Both clients recovered full reuse when the exports were restored.
The tests compare incremental results with a fresh check. The counts
measure type checking. They say nothing about downstream core work.

### 5. Strengthen the five public specifications

Use an independent caller for each property. Keep the proof about the
public operations separate from any private representation lemma.

| Example | Next property to establish |
|---|---|
| Hash map | [Proved for unequal keys](hashmap/DIARY.md#keeping-another-key-readable), including colliding deletions. Absence of a removed key needs a separate law and a condition on duplicates. |
| JSON | [Proved for singleton counters](json/DIARY.md#making-success-part-of-the-spec) with room for the digits. The external caller also constructs requests independently. |
| LZ4 | [Proved for both encoders](lz4/DIARY.md#a-round-trip-for-every-literal-length) at every fitting input length. Compressed blocks with matches still need acceptance tests. |
| B+ tree | [Proved the exact prefix](bplus/DIARY.md#the-first-eligible-keys) on ordered trees. The singleton constructor supplies the ordering proof. General updates still need to preserve it. |
| Allocator | [Proved first fit](allocators/DIARY.md#proving-first-fit) for every permitted width. A client can use a released block to bound the next result. |

### 6. Evaluate proof tests and specification mutation

[The scenario runner](PROGRAMS.md#checking-the-scenarios) now compares
all ten functions outside eleven proof blocks. A deletion to `Empty`
used to pass the verifier and fail the client. It now fails at the proof
of passage through the changed slot. A second mutation leaves the
deleted entry in place. That still verifies and fails a client.
The tree rejects an invented key at the leaf read and a skipped
lower endpoint at the skip proof. Withholding either membership or
prefix coverage breaks the one-slot caller. Refusing to split still
verifies and fails a test that spans pages.
The allocator now rejects a later fit at the return. Withholding
the ordering guarantee alone breaks the first-fit scenario.
LZ4 now checks a scenario without holes. Withholding the public
byte guarantee breaks that client at its second claim. Cutting off
an extension after one 255 fails inside the length reader.
For JSON, returning `None` unconditionally now fails at verification.
Restricting this refusal to nonempty keys after the counter reader
misses still passes verification and fails a duplicate-key test. The
[earlier run][polish] at `a3231ae9c` covered the original nine proof
omissions and five client failures. Keep the stronger behavior in the client
where the public contract intentionally leaves it unspecified.

If compiler enforcement becomes a language guarantee, give it one RFC
and one build covering allowed replacements, hygiene, public visibility,
diagnostics and
erasure. Use explicit public lemmas for reusable laws. A private test
cannot silently strengthen a client's assumptions. Keep mutation runs
opt-in and outside normal checking.

### 7. Build proof receivers

Use the public laws that survived steps 5 and 6. Revisit the restriction
to proof results and check ordinary logical return values, visibility
and inherent method ownership against the rules for other logical types.
Keep free lemmas available independently of method syntax.

**RFC 0182.** After acceptance, index methods by resolved proposition
and member name. Check ownership, visibility, uniform headers and
duplicates at declaration time. Bind the receiver once. Feed its
arguments to the same logic call checker as a free lemma. Retain the
result for the next call and for simple immutable bindings. Use the
same index for completion. Run all twenty RFC cases. Require the
strict lower-bound proof, the missing-middle rejection and preservation
of the old snapshot across writes. Confirm an unrelated family or an
opaque `p: Prop` cannot acquire a method from the requested result.

### 8. Continue the program collection

Five of [50 program briefs](PROGRAMS.md#the-50-programs) have working
packages. Follow the [program checklist](PROGRAMS.md#adding-a-program)
for the remaining briefs. Record public guarantees, counterexamples,
test ergonomics, compile costs and runtime observations in each diary.

## Evidence for the related fixes

| Area | Next step and evidence of completion |
|---|---|
| Bounds at branch joins | [The tree descent](bplus/DIARY.md#carrying-a-bound-through-a-branch) now gets the proof placement hint on [#973][polish]. A broken arm fails where it is written. The [JSON cursor](json/DIARY.md#a-bound-on-both-short-circuit-paths) keeps the common upper bound after either short-circuit operator. A stale value, a strict bound and an invalidating write still fail. |
| Option match in an explicit proof | The [allocator proof](allocators/DIARY.md#starting-with-a-fresh-arena) uses the existing [explicit case rule](../design/decisions/explicit-value-cases.md). [#973][polish] checks both arms, a named equation and a payload. Missing or stale premises fail. |
| Generic proposition with a logical trait member | [Four driver tests in #973][polish] cover a downstream caller, missing and mismatched bounds, a growing cycle and a live slot. All nine map tests passed with the [private witness](hashmap/visible.patch). Reuse [#902][hash] for equal-key hash laws. |
| Array contents and comparisons | The [fresh arena](allocators/initial.patch) uses `repeated_at` from [#973][polish]. Driver tests cover arbitrary elements, an empty array, an interior slice and a stale read after a write. The [repeat measurement](allocators/DIARY.md#keep-the-bound-at-the-list-length) shows where the existing length theorem saves work on valid and invalid proofs. State the length once and use that bound for both the read and the lemma. The [B+ tree scan test](bplus/DIARY.md#comparing-a-complete-scan-buffer) exercises the checked fixed-array comparison in [#973][polish], including an intentionally wrong final cell. The [private array](hashmap/DIARY.md#keeping-the-slots-private) proves capacity with `as_slice()` on main. The failure contract still needs the full-slice capture. The [#941][borrow] views in [#943][len-build] expose no usable length law to the wrapper. |
| Proof failures | The two [proof failure examples][polish] now keep their source locations, including after edits. The [LZ4 test](lz4/DIARY.md#reading-the-failed-round-trip) retains binder and buffer names. Driver tests distinguish earlier values and name facts outside the goal. The [map hint](hashmap/DIARY.md#moving-both-inputs-of-a-remainder) suggests applying the fact to `v` and supplying one more argument. A strategy can name `reads`. The bare hole and ambiguous closures still lack some names. [P0232][polish] now suggests extracting a proof helper. Check text and JSON after shifting the source. |
| Tests and linking | [The assertion report](lz4/DIARY.md#locating-an-assertion-in-a-helper) on [#973][polish] follows the executed branch and the current source across edits. Tests check single evaluation, explicit aborts and reuse. [W0007](lz4/DIARY.md#finding-a-pending-body-before-linking) in [#973][polish] follows the executable dependency graph from main. The tests check both outputs after moving the call, two implementations of the same method and an unused helper. |
| Proof transport | [Binary congruence](hashmap/congr2.patch) moved both operands of a remainder and [two endpoints](json/congr2.patch) of a JSON span. Swapping either pair failed. The [range trial](ranges/README.md) kept the overlapping match recurrence and fill value separate. The cursor test advances on both short-circuit paths. |
| Performance and conventions | [Proof timings](#where-the-checker-spent-time) identify individual requests and separate core work from typed-body reuse. [Erasure checks](ranges/README.md#erasure-and-cost) compare the same executable paths. The [guide](README.md#coming-from-rust) covers `&mut` places, discarded results and the `Heap` constraint. |

## Where the checker spent time

With the [#973 driver][polish] at `ead7a99fe`, start with a fresh copy
of each package, then repeat in place and once more after inserting
`// shifted` as the first line of `src/lib.prvb`.

```sh
proverb check --lib --threads 1 --proof-timings --timings-json times.json
```

The fresh check reused no typed bodies. Both repeats reused all 127.
The `chapter13-check` reports still contained 1,609 proof requests per
pass across the five packages. That distinction matters when deciding
whether a slow edit is a cache failure. The opt-in timing data covers
body checking, excluding standalone logic definitions. A single request
can handle several holes and has **one** elapsed time.

| Package | Typed bodies reused on repeat | Bodies with timing data | Requests | Hole occurrences without a site / total | Expensive requests |
|---|---:|---:|---:|---:|---|
| JSON | 37 | 34 | 705 | 489 / 773 | [`quad`](json/src/strings.prvb#L262) |
| Map | 35 | 11 | 139 | 72 / 131 | [`probe`](hashmap/src/lib.prvb#L208) |
| Tree | 21 | 18 | 271 | 119 / 313 | [`copy_keys`](bplus/src/impl.prvb#L80) |
| Allocator | 23 | 11 | 236 | 132 / 290 | [`paint`](allocators/src/impl.prvb#L251) and `take` |
| LZ4 | 11 | 7 | 258 | 112 / 329 | [`unpack`](lz4/src/impl.prvb#L127) |

The four underscores in JSON's `Hex::Digit` had four distinct byte
ranges in one request. [Naming the claims earlier](json/DIARY.md#where-to-prove-a-hex-digit)
saved a median 979 ms fresh and 674 ms unchanged in the JSON package
with the same compiler and identical C output. LZ4's largest request landed on the proof of
`copy` all three times. [Moving the proof to a helper](lz4/DIARY.md#a-smaller-context-for-the-copy-proof)
saved a median 384 ms fresh and 326 ms unchanged across the whole LZ4
package. A missing location can be a generated
obligation. Counting it as the nearest written underscore would
misattribute work. The same compiler rejected all nine omissions and
the five verified mutations failed their independent client tests.

## Compile-time acceptance criteria

Compare two release drivers built with the same toolchain and features.

```sh
python3 examples/compare_checks.py /path/to/base/proverb /path/to/head/proverb --samples 6
```

The [runner](compare_checks.py) checks all five packages with one worker.
It alternates the order of the drivers and discards a warmup pair.
Each driver has a separate temporary `PROVERB_SYSROOT` across all rounds.
Two binaries installed next to each other can otherwise invalidate
each other's compiled std on every switch. The package cache is fresh
at the start of each pair of checks. The runner verifies the typed-body
counts for a fresh check and an unchanged repeat. Each row shows the two medians, the median of the paired
differences and the smallest and largest differences in milliseconds.
Use `--json` to keep driver hashes and the individual stage reports.
On Unix, add `--cpu` to compare child CPU time including startup.
JSON keeps the wall reports and identifies `child_cpu_ms` as the
summary field. Add `--edit` for a third check after inserting
`let _ = 0u8;` into `bench` in each temporary copy. The runner requires
one recomputed typed body and reuse of every other body, including
`main`. Use `--package json` to isolate one workload. This
measures checking only. Run the client tests and incremental suite separately.

At `e0a30a909` on [#973][polish], the five-package paired median
difference against `6537054ed` was +2.23% fresh and +1.85% unchanged
in six rounds during another build. Repeating for eight rounds with
that build finished gave +0.50% and −2.31%. The paired totals varied
by −582 to +315 ms fresh and −250 to +71 ms unchanged. The type checker
alone moved by +0.92 and +0.17 ms in the second run. These measurements
cover the diagnostic changes through that commit. They exclude the
later array comparison. Each of the nine proof omissions and all five
implementation mutations were detected at the same revision.

At `ec9eb3097`, including fixed-array comparisons, the eight-round
paired differences were −1.46% fresh and −2.97% unchanged against
the same base. They ranged from −739 to +86 ms fresh and −259 to
+174 ms unchanged. All nine omissions and five mutations were caught
again. These timings vary enough that I would not claim a speedup.
The [separate array check](bplus/DIARY.md#comparing-a-complete-scan-buffer)
also varies the length on both sides of the acceptance boundary.

After moving fixed-array comparison into foundation (`0369520bb`),
I ran eight more rounds while other builds were running. I repeated
the measurement pinned to one CPU with `--cpu --json`. Each entry
below is the median paired percent change in the sum across the five
programs, with the minimum and maximum paired differences in ms.

| Measure | Fresh | Unchanged |
|---|---:|---:|
| First run, elapsed | +5.55% [−927, +2,237] | +2.68% [−2,637, +3,016] |
| Repeat, elapsed | −1.42% [−2,605, +4,547] | −2.87% [−4,865, +4,399] |
| Same repeat, child CPU | −3.27% [−851, +477] | −3.87% [−2,868, +2,254] |

The slowdown did not repeat. Even CPU time varied widely under load.
Use instruction counts to check small changes. These measurements
exclude the later proof location and length changes.

### Fresh, unchanged and edited programs

At `a3231ae9c` I ran two sets of eight alternating pairs against
`6537054ed` on the same CPU with `--edit --cpu --json`. Each set had a
separate warmup. This includes the benchmark entry points. Both drivers
checked 140 typed bodies fresh across the five packages, reused all
140 unchanged and recomputed just the five edited bodies after the
changes. The [scenario runner](check_scenarios.py) separately checked
the nine omitted proofs and five mutated implementations on this build.

| Median paired change across five programs | Fresh | Unchanged | One edit per package |
|---|---:|---:|---:|
| CPU, first eight pairs | +0.79% | −4.60% | −0.67% |
| CPU, second eight pairs | −2.02% | +4.73% | −1.52% |
| CPU, all sixteen | −1.29% | +2.67% | −0.67% |
| Elapsed, all sixteen | +1.10% | +2.67% | −1.22% |
| Elapsed range in ms | −728 to +423 | −840 to +1,952 | −1,307 to +2,202 |
| Type checking alone in ms | −1.29 | −3.27 | −0.68 |
| Core checking alone in ms | +21.66 | +214.02 | −58.91 |

On unchanged inputs, core checking was slower in ten pairs. Its
changes ranged from −638 to +1,881 ms. The CPU change switched sign
between runs. This shared machine could not resolve a small regression.
The [instruction gate][cost-gate] passed on the same commit. The
largest increases were +1.59% per std line and +0.46% on `long`.
The [allocator diagnostic](allocators/DIARY.md#how-much-does-reporting-the-right-call-cost)
also exposed a slow rejection on both compilers when a bad proof
followed a long chain of local aliases. At `575473356` the same
rejection with 512 aliases took 191 ms of CPU time instead of
5,439 ms. With one successful hole per binding, the same stage still
showed roughly quadratic growth on both revisions.

I repeated the full five-package run after that fix at `575473356`.
These are eight alternating pairs against `6537054ed` with the same
flags, one worker pinned to a CPU, and the same reuse counts. The
first two rows show median paired percentage changes. The last three
give median paired differences in elapsed ms at individual stages.

| Measure | Fresh | Unchanged | One edit per package |
|---|---:|---:|---:|
| CPU | +1.62% | +1.54% | −3.09% |
| Elapsed | +0.92% | −1.75% | −4.97% |
| CPU range in ms | −1,110 to +1,528 | −1,786 to +1,630 | −1,455 to +373 |
| Type checking | +7.48 | +0.13 | +1.25 |
| `chapter13-frontend` | −59.59 | −35.69 | −7.08 |
| `chapter13-check` | −86.35 | −1.58 | −251.99 |

The nine proof omissions failed at their intended goals again. Each
of the five mutations verified and failed its independent client test.
The [binding comparison](allocators/compare_bindings.py) also rejected
the old error location on main. It checks the location on the second
compiler as well as the verdict.

To isolate the change to search, I also compared `575473356` with
`a3231ae9c` directly over eight more alternating pairs. The CPU changes
were −2.97%, +1.17% and +4.17% in the same order. For edits the paired
differences ranged from −3,070 to +1,834 ms. Median elapsed changes for
the edit were +2.54 ms in `chapter13-frontend`, where the change runs,
and +295 ms in `chapter13-check`. The latter also moved by −188 ms
on fresh checks. These runs do not establish a consistent change in
the cost of checking valid programs.

### One proof supplying many arguments

I used a single proposition `Binding(x0, …, xN)` over natural numbers
and a lemma `keep` that returns its proof unchanged. The caller gives
`keep(h)` no explicit arguments. In one version both declarations use
`@(Binding(…))`. In the other the caller uses `@Binding(…)`. Swapping
the last two arguments in the caller's result must fail. This exercises
existing inference and the spelling fix, independently of the new
sources of evidence proposed in RFC 0088.

The following are median type-check times in ms across eight alternating
pairs per case with the release driver at `0369520bb`, one thread and
one pinned CPU. Every positive case checked. Each swap failed with
P0312 or P0200. Only the number of arguments changed.

| Arguments | Both grouped | Mixed spelling | Swapped, grouped | Swapped, mixed |
|---:|---:|---:|---:|---:|
| 16 | 3.72 | 3.41 | 3.48 | 3.24 |
| 32 | 3.34 | 4.23 | 3.55 | 3.42 |
| 64 | 4.34 | 4.61 | 4.23 | 3.97 |
| 128 | 5.23 | 5.47 | 5.73 | 5.38 |
| 256 | 7.27 | 7.17 | 6.90 | 6.68 |
| 512 | 12.40 | 12.62 | 11.73 | 12.64 |

Neither spelling showed a sudden increase in the medians. These are
elapsed times under load. In particular, the 128-argument successful
pairs ranged from −4.48 to +21.78 ms. Structural work counters are
still necessary to judge the cost of new inference rules.

### Review criteria

**Target zero overhead on unchanged code.** These are engineering targets
for reviewing the PRs. The repository's existing gates still apply.

- **No speculative inference.** Read stated inputs in one direction.
  Never call proof search to choose a method, generic argument, unfolding
  or branch. An unresolved argument requests an annotation. Disagreement
  creates the ordinary, separately checked obligation.
- **Count work.** Index binders, fields and method heads by resolved
  identity. Share substitutions and result nodes. Measure visits, lookups,
  copied nodes and generated obligations. For fixed signatures, target
  linear extra work in written arguments, unique instantiated nodes and
  emitted obligations. Count the size of the emitted terms separately.
  A small syntax tree that generates a large term is still a regression.
- **Break cycles.** Track each pending resolution in the item. A repeated
  active key fails locally. Also require a decreasing structural step
  or an explicit limit where growing substitutions can create fresh keys.
  Cache completed results per version and invalidate on the dependencies
  actually read. Never chase a body in a different item to infer a fact.
- **Stress failures too.** Double chain length, simultaneous argument
  count, number of unrelated methods, branching and nested substitutions
  independently. Use 16, 32, 64 and 128 as starting sizes. Include a
  shared diamond, a cycle, repeated missing lookup, an endpoint mismatch
  and a final bad proof. Compare a single hole after the last binding
  with a fresh hole in every binding. A doubled fixed-width chain should add about
  twice the work. Investigate sustained faster growth before approval.
- **Compare the same machine and flags.** Alternate base and branch on
  the five examples and on explicit versus abbreviated clients. Report
  stage medians and spread, fresh, no-op and leaf edits. Verify unchanged
  dependency counts and agreement with a fresh check, including failure
  and recovery. Run the [incremental suite](../perf/README.md#incremental-regression-suite)
  for AOT and Jitter. Keep the repository's 5% instruction gate. It is
  a backstop. Investigate repeatable smaller regressions too.

[polish]: https://github.com/nikhilgarg28/proverb/pull/973
[cost-gate]: https://github.com/nikhilgarg28/proverb/actions/runs/52441233090/job/162225057494
[examples]: https://github.com/nikhilgarg28/proverb/pull/952
[slices]: https://github.com/nikhilgarg28/proverb/pull/962
[slice-build]: https://github.com/nikhilgarg28/proverb/pull/971
[methods]: https://github.com/nikhilgarg28/proverb/pull/970
[method-build]: https://github.com/nikhilgarg28/proverb/pull/972
[inference]: https://github.com/nikhilgarg28/proverb/pull/317
[inference-build]: https://github.com/nikhilgarg28/proverb/pull/974
[len]: https://github.com/nikhilgarg28/proverb/pull/940
[len-build]: https://github.com/nikhilgarg28/proverb/pull/943
[numeric]: https://github.com/nikhilgarg28/proverb/pull/893
[borrow]: https://github.com/nikhilgarg28/proverb/pull/941
[hash]: https://github.com/nikhilgarg28/proverb/pull/902
[project]: https://github.com/nikhilgarg28/proverb/pull/989
[project-build]: https://github.com/nikhilgarg28/proverb/pull/993
[ext]: https://github.com/nikhilgarg28/proverb/pull/988
[ext-build]: https://github.com/nikhilgarg28/proverb/pull/991
[bounds]: https://github.com/nikhilgarg28/proverb/pull/985

[ranges-rfc]: https://github.com/nikhilgarg28/proverb/pull/995
[ranges-build]: https://github.com/nikhilgarg28/proverb/pull/996
[range-cost]: https://github.com/nikhilgarg28/proverb/blob/codex/build-logical-ranges/issues/logical-range-check-size.md
