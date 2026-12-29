# What the first five programs exposed

The [delivery plan](PLAN.md) pairs each new feature with its build and
gives the compile-time checks for both. [PR #973][polish] now
holds the 14 reports from the [five diaries](PROGRAMS.md#field-notes)
and six from proof inference. Fifteen of the 20 are marked resolved
on that branch. [#974][inference-build] resolves the other five,
including the applied decoder guarantee. A [follow-up][inferred-conjunction]
now removes the last intermediate annotation. Outside those 20, #973 also
resolves a spelling difference from the slice RFC and an unused import
warning from the map experiment. None of the fixes is in the baseline
[`6537054ed`][base].

I checked one failure per issue against that compiler. For 17 I used
the standalone examples, including running the assertion in a test
package and building the zero-length and checked-add cases. For two I
edited copies of the B+ tree. For the last I reduced the LZ4 failure to
a nested lemma call. These checks confirm the symptoms. They do not
exercise every acceptance criterion or every branch together.

## Fixes in the combined PR

[#973][polish] supersedes the two original issue PRs (#961 and #968)
and six fix PRs (#963–#967 and #969). The diaries link to those individual
experiments for their original measurements and tests.

| Problem | What the PR changes | Remaining boundary |
|---|---|---|
| [LZ4 checked addition][checked-add-body] passes `check` and fails `build` | [Checked addition][polish] supplies signed and unsigned integer bodies. | Keep the [width-independent bodies](lz4/DIARY.md#checking-addition-at-both-pointer-widths) when combining with [#893][893]. W0007 warns about reachable pending bodies. |
| [A generic array repeat reaches length zero][zero-length-array-repeat] | [The zero-length fix][polish] avoids P0900 and evaluates the initializer exactly once. | Proving the contents of a nonempty repeat is separate. |
| [`self.index(key)?` in the generic map][try-generic-index-bound] | [The generic fix][polish] resolves `Try` despite an unrelated `K: Eq`. The successful index still needs a bound. | This covers the reported trait resolution failure. It does not infer a missing postcondition. |
| [JSON captures `snap!(a[..])`][capture-slice-expression] | [Full-slice capture][polish] captures a whole array or slice without a temporary loan. | Partial ranges and calling `.len()` on the result are separate. |
| `@Run(...)` versus `@(Run(...))` | [The application fix][polish] matches both forms by declaration and arguments, including inferring the whole application as a `Prop`. | Bare `@p` is handled separately below. |
| [Bare proposition names][proof-inference-named-propositions] | [The spelling fix][polish] matches `@p` and `@(p)` by the resolved binding. | A hole alone still gives P0281. The shadowing test keeps the original binding. |
| [Projected operands][proof-inference-projected-terms] | [The projection fix][polish] uses the checked field types in `h: @(p.x == p.y)` to resolve `exact(h)`. | A swapped result or different receiver fails. Inferring arguments from a stored proof is separate. |
| [Byte string as a slice][byte-string-slice] | [Byte string lowering][polish] passes `b"abc"` to `&[u8]` through an immutable array. The driver tests cover empty, zero and non-UTF-8 bytes. | Ordinary text still requires UTF-8. By-value byte-array expressions are outside this fix. |
| [Location of a failed proof step][proof-inner-expression] | [#973][polish] points to `prior(j, p, q)` and shows both propositions. The LZ4 mask failure names the hole and shows the assignment and required claim. The [allocator error](allocators/DIARY.md#preserving-disjoint-intervals) points to the invalid composition even when the next proof has a hole. Text and JSON follow line shifts. [Skipping search under the bad binding](allocators/DIARY.md#how-much-does-reporting-the-right-call-cost) cut a rejection with 512 aliases from 5,439 to 191 ms. | A closure with several possible failing statements still uses the enclosing site. |
| [Generic proposition with a logical trait bound][prop-logical-trait-bounds] | [#973][polish] passes the interfaces of `K: Copy + Key` and its supertraits. The [map experiment](hashmap/DIARY.md#packaging-the-probe-witness) replaces a quantified witness with a private proposition. | The map still needs the hash law for equivalent keys. [#902][902] addresses that independently. |
| [Matching an option inside a proof][option-match-proof] | A match on a runtime read supplies its equation to each written proof arm. The [allocator](allocators/DIARY.md#starting-with-a-fresh-arena) proves the final result is `Some(0)`. | A missing premise, different payload or stale read fails. The caller still chooses the case split. |
| [Initial values of a repeated array][repeated-array-contents] | `repeated_at` proves a read for any in-bounds index. The [allocator patch](allocators/initial.patch) skips the reset loop. | Clients still project snapshot equality with `congr`. For large arrays, [state the length once](allocators/DIARY.md#keep-the-bound-at-the-list-length) and pass the same bound to the read and lemma. Converting an explicit literal bound can still count elements. |
| [Failed proof shows `_` for both buffers or offsets][strategy-runtime-names] | [The LZ4 failure](lz4/DIARY.md#reading-the-failed-round-trip) shows `out[i] === input[i]`. The diagnostic distinguishes earlier parameter values from current reads, including in other facts. | An inferred quantifier can have a fresh name. An intermediate value with no unambiguous name may still appear as `_`. |
| [Bounds disappear after a branch][branch-join-bound] | [The B+ tree](bplus/DIARY.md#carrying-a-bound-through-a-branch) now gets the location of the choice and the suggestion to move `bounds = _` into each continuing arm. | The [JSON cursor](json/DIARY.md#a-bound-on-both-short-circuit-paths) now keeps the same bound on both short-circuit paths. The checker still requires an explicit proof on each path when the reasons differ. |
| [Whole-array equality][compare-fixed-arrays] | [The tree's scan test](bplus/DIARY.md#comparing-a-complete-scan-buffer) now compares the entire output in one assertion on [#973][polish]. The proof uses an ordinary loop and `list_equiv_reads`. | A wrong last element fails at runtime. Wrong lengths, element types and a reversed postcondition fail at compile time. A custom relation may ignore a field and both inputs remain usable. |
| [Which assertion aborted a test][test-assert-locations] | [The LZ4 failure](lz4/DIARY.md#locating-an-assertion-in-a-helper) now shows the executed file, line, column and expression in text and JSON. The runner reuses compiled code when only the line changes. | A direct call to the built-in assertion carries a test-only identifier. Explicit aborts still report the process failure alone. |

## Where a proof gets its arguments

[Proposed RFC 0088](../design/rfcs/0088-proof-argument-inference.md#stated-propositions)
uses a proof's **stated proposition** to infer omitted arguments. In
[#974][inference-build] the four cases below work without spelling
`<Nat, x, y>`. These are separate from the decoder experiment below.

| Source | Short call | What a wrong implementation would accept |
|---|---|---|
| [Lemma result][proof-inference-call-results] | `exact(give(b, a, h))` uses the instantiated signature, even across a package boundary. | Swapping the result to `a === b` without applying symmetry. |
| [Proof expression][proof-inference-proof-expressions] | `exact({ h })` and `exact(prove!(x == y))` use the block tail or written goal. | Letting a local escape from the block or inferring a claim from a bare hole. |
| [Named facts][proof-inference-fact-names] | `exact(h)` reads a condition named by `if h:` or a guarantee named by `# (h)`. | Transferring the fact to a value assigned after the call. |
| [Proof field][proof-inference-proof-fields] | `exact(p.same)` works on a snapshot and a shared borrow. The [structural model](../spec/02-types.md) still omits proofs. | Using the evidence for a second pair, or using a private field in another package. |

## The related LZ4 case

An unconditional guarantee such as `sym(h(0))` and a [conditional
one][returned-proof-after-match] both work on [#974][inference-build].
For the latter, match the result that came back with `h`. In LZ4 I could
use the same named proof [in both arms](lz4/DIARY.md#using-the-same-guarantee-in-both-arms).
In the [latest run](lz4/DIARY.md#removing-both-intermediate-proof-types),
`let all = read(room);` and `let copy = right(all);` both work.
The compiler retains any premises the author wrote. For arithmetic
in closures, [#973][polish] reads the [parameter type](https://github.com/nikhilgarg28/proverb/blob/codex/example-polish/issues/proof-closure-arithmetic.md)
from the immediate quantified binding, result or constructor part.

## Which suggestions can share a solution?

These are design and workflow requests from the diaries, outside the
issue count above. The PR numbers distinguish work on a branch from
features available to a client today.

| Suggestion | Disposition |
|---|---|
| Make examples easy to find and copy | [#952][952] moves the collection to `examples/`. The [guide](README.md) gives agents and people a path from a public contract through its implementation to an independent caller. |
| Give captured slices the logical sequence operations | [RFC 0181][slice] in [#962][962] proposes `snap!(s).len()`, indexing, sublists and the other list operations. On the baseline `model!(s).len()` checks and `snap!(s).len()` gives P0203. [#993](https://github.com/nikhilgarg28/proverb/pull/993) checks `snap!(s).len()` and bounded indexing directly. The snapshot retains its size evidence. |
| Avoid writing `u8::model(read_at(xs, i, _))` | In a proposition over a runtime slice, `s[i]` already gives the modeled byte. With `xs: List<Snap<u8>>` the read returns an exact snapshot. RFC 0181 keeps that distinction. A lossy custom model cannot establish preservation of every field. General automatic conversion and a logical indexing trait are deferred. |
| Cut down the copy, prefix, frame and preservation lemmas | [#962][962] replaces the proposed family of helpers with `RangeEq` and three free lemmas. `compose` chains copies, `join` joins adjacent ranges and `at` recovers one element. Prefix extension is a join with a singleton. The [three checked clients](ranges/README.md#taking-the-lemmas-from-std) passed both with a local module and with imports from std on #971. LZ4 still needs a recurrence for overlapping matches. A paint still needs a fill-value fact. |
| Select and compare parts of a list | [#971](https://github.com/nikhilgarg28/proverb/pull/971) proves the conversions between bounded agreement and ordinary equality of sublists. [#995](https://github.com/nikhilgarg28/proverb/pull/995) proposes strict half-open brackets. The [explicit reference](https://github.com/nikhilgarg28/proverb/pull/996) caught rapid growth when proof obligations mention the previous selection. |
| Discover lemmas through `h.` and reuse them across modules | [RFC 0182][methods] in [#970][970] generalizes the receiver sketch from #962. A library can attach checked methods to `@(Sorted(xs))` or `@(RangeEq(...))`. No general `Range` data type is required. Completion can list the public signatures. Neither the method checker nor completion ships in this proposal. |
| Stop repeating unchanged slice lengths | Accepted RFC 0176 on [#940][940] and the implementation on [#943][943] are open drafts. The [LZ4 decoder](lz4/DIARY.md#which-length-proofs-can-go-away) now checks on #943 with one local fact replacing two mutable witnesses. The signature still needs a bound. Both incorrect writes failed. |
| Express a map with hidden storage | [#902][902] proposes `Hash` with a law for equal keys. [#941][941] works on borrowing and array views. The [checked private array wrapper](hashmap/DIARY.md#keeping-the-slots-private) uses #973 to prove capacity and read after insertion. The failure contract still mentions the representation. On #943, only `as_slice()` carried the capacity proof through the wrapper. Neither generic borrowing method did. |
| Make proof transport cheaper | [#973][polish] adds `congr2` for two changing inputs. It covers [remainder](hashmap/DIARY.md#moving-both-inputs-of-a-remainder) and [transport inside a proposition](json/DIARY.md#moving-both-ends-of-a-span). The [cursor check](json/DIARY.md#a-bound-on-both-short-circuit-paths) reuses the common postcondition. [RFC 0120](../design/rfcs/0120-remove-rewrite.md) removed `rewrite`. Try library lemmas first. |
| Explain how to use a quantified fact | [RFC 0104](../design/rfcs/0104-proof-holes.md) bounds implicit work. [Explicit search](../design/rfcs/0144-by-search.md) also missed the map's `forall`. [#973][polish] suggests `v` and one more argument. The [strategy diagnostic](hashmap/DIARY.md#moving-both-inputs-of-a-remainder) names `reads`. For P0232 [#973][polish] now suggests a proof-returning helper when unpacking a witness. [RFC 0131](../design/rfcs/0131-let-takes-a-proof-apart.md) permits some destructuring without letting a witness escape. |
| Warn at check time about reachable pending std bodies | [W0007 in #973](lz4/DIARY.md#finding-a-pending-body-before-linking) points to a reachable use and its pending declaration. A library check without main and a dead helper stay quiet. A build still rejects a missing body. |
| Make slow checks explainable | [#973][polish] adds opt-in [per-function and per-request timings](PLAN.md#where-the-checker-spent-time). Some generated holes have no source site and grouped holes share one measurement. [Slow refusal after a sorted search](../issues/slow-refusal-after-a-sorted-search.md) is related. In [JSON](json/DIARY.md#cost-of-the-projection-proof) a warm rebuild reused 36 of 36 typed bodies and spent 1,633 ms in core checking. |
| Reduce repeated work | [#889][889], [#890][890] and [#899][899] merged improvements to dev checks, sharing and std parallelism. The JSON measurement above is a reason to measure unchanged core checking independently. It is not a prediction for a newer compiler. |
| Separate runtime regressions from proof cost | The [LZ4 diary](lz4/DIARY.md#runtime-and-checking-cost) records a change in the generated loop after extracting a helper. Inlining recovered the speed locally. Compare erased code and equivalent executable paths before attributing a change to proofs. |
| Make Rust differences easy to diagnose | `&mut` parameters already denote places (P0206). Ignoring a value requires `let _ =` (P0289). The map benchmark used inline storage because its defined `extern fn` could not require `Heap`. The [guide](README.md#coming-from-rust) links each convention to a working example. |
| Let a human own a scenario and delegate only proof blocks | [RFC 0051](../design/rfcs/0051-module-specs.md) checks public contracts and theorem signatures. [Eight scenarios](PROGRAMS.md#reading-the-specs) use ten `todo` replacements. The [scenario check](PROGRAMS.md#checking-the-scenarios) now compares the surrounding bytes and tests each missing proof. Compiler enforcement and a first-class proof test runner remain open. |
| Detect a vacuous or weak spec | Independent client proofs work today. [All five diaries](PROGRAMS.md#field-notes) include a wrong implementation that still verified, such as rejecting nonempty JSON queries after the counter path misses. Keep positive input classes, mutation checks and runtime oracles. The [mutation runner](check_scenarios.py) reproduces one such gap per package and checks the named client failure. It also checks that [always returning None](json/DIARY.md#making-success-part-of-the-spec) or [breaking a probe chain](hashmap/DIARY.md#keeping-another-key-readable) now fails verification. It cannot find new gaps by itself. |

## Suggested order

See [the delivery plan](PLAN.md) for dependencies, regression tests and
the scope of each build.

1. **Make a returned proof as useful as a typed local.** Test nested
   applications, named facts and both projection cases before building
   method chains. `sym(h(0))` is the shortest example of the cost to a
   client. Fixing the spelling alone leaves this failure untouched.
2. **Check range selection at depth.** Compare [the std calls](ranges/README.md#taking-the-lemmas-from-std)
   with the proposed snapshot operations and receiver form. Keep the
   rejected edits, typed-body counts and emitted C comparisons.
3. **Make the next failure actionable.** Show the inner goal, source
   names, matching quantified fact and time spent there. Keep a failing
   assertion with a known location as the equivalent test for runtime code.

[889]: https://github.com/nikhilgarg28/proverb/pull/889
[890]: https://github.com/nikhilgarg28/proverb/pull/890
[893]: https://github.com/nikhilgarg28/proverb/pull/893
[899]: https://github.com/nikhilgarg28/proverb/pull/899
[902]: https://github.com/nikhilgarg28/proverb/pull/902
[940]: https://github.com/nikhilgarg28/proverb/pull/940
[941]: https://github.com/nikhilgarg28/proverb/pull/941
[943]: https://github.com/nikhilgarg28/proverb/pull/943
[952]: https://github.com/nikhilgarg28/proverb/pull/952
[962]: https://github.com/nikhilgarg28/proverb/pull/962
[970]: https://github.com/nikhilgarg28/proverb/pull/970
[base]: https://github.com/nikhilgarg28/proverb/commit/6537054edd02f3ee24aafc2a2aa07c27743e68f9
[slice]: https://github.com/nikhilgarg28/proverb/blob/7b2a35410ea0d3665d303c1cef8eedda8151d05f/design/rfcs/0181-slice-proofs.md
[methods]: https://github.com/nikhilgarg28/proverb/blob/f0bcf000756e542fd021243a6fab3ccd5914c6c1/design/rfcs/0182-proof-methods.md
[branch-join-bound]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/branch-join-bound.md
[byte-string-slice]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/byte-string-slice.md
[capture-slice-expression]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/capture-slice-expression.md
[checked-add-body]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/checked-add-body.md
[compare-fixed-arrays]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/compare-fixed-arrays.md
[option-match-proof]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/option-match-proof.md
[proof-inner-expression]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/proof-inner-expression.md
[prop-logical-trait-bounds]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/prop-logical-trait-bounds.md
[repeated-array-contents]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/repeated-array-contents.md
[inferred-conjunction]: https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-argument-through-inferred-conjunction.md
[returned-proof-after-match]: https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/returned-proof-after-match.md
[strategy-runtime-names]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/strategy-runtime-names.md
[test-assert-locations]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/test-assert-locations.md
[try-generic-index-bound]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/try-generic-index-bound.md
[zero-length-array-repeat]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/zero-length-array-repeat.md
[proof-inference-call-results]: https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-inference-call-results.md
[proof-inference-fact-names]: https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-inference-fact-names.md
[proof-inference-named-propositions]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/proof-inference-named-propositions.md
[proof-inference-projected-terms]: https://github.com/nikhilgarg28/proverb/blob/575473356f684d943e783d505a2c90ad6932d481/issues/proof-inference-projected-terms.md
[proof-inference-proof-expressions]: https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-inference-proof-expressions.md
[proof-inference-proof-fields]: https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-inference-proof-fields.md
[polish]: https://github.com/nikhilgarg28/proverb/pull/973
[inference-build]: https://github.com/nikhilgarg28/proverb/pull/974
