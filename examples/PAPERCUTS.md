# What the examples exposed

## Borrowed archives

The [archive diary](rkyv/DIARY.md#reduced-compiler-cases) records five
initial cases and [two from the codec](rkyv/DIARY.md#two-more-compiler-cases) from [the RFC 0111 build](https://github.com/nikhilgarg28/proverb/pull/914).
These are separate from the first five programs' counts below.

| Operation | Result and workaround |
|---|---|
| [Carry a named proposition in a struct](rkyv/DIARY.md#carry-a-proposition-in-a-struct) | P0300 on drop or P0907 with `Copy`. A logic function returning the same proposition checks in both cases. |
| [Pass a returned proof directly to `subst`](rkyv/DIARY.md#inline-a-returned-proof) | P0300. Name the intermediate proof with its type. |
| [Borrow text as bytes](rkyv/DIARY.md#borrow-text-as-bytes) | P0300 points to the function body. The writer accepts bytes and checks UTF-8. |
| [Use `u16::to_le_bytes`](rkyv/DIARY.md#encode-a-little-endian-word) | Check passes, build reports a pending body. Division and remainder give a provable encoding. |
| [Compare two slices](rkyv/DIARY.md#two-more-compiler-cases) | P0300 on direct equality. The client needs a loop and a proof of list equality. |
| [Require exact equality on the model of a generic type](rkyv/DIARY.md#two-more-compiler-cases) | P0300 on the projected bound. A local comparison trait gives the needed law. |

## The first five programs

The [delivery plan](PLAN.md) pairs each new feature with its build and
gives the compile-time checks for both. [PR #973][polish] now
holds the 14 reports from the [five diaries](PROGRAMS.md#field-notes)
and six from proof inference. Nine of the 20 are marked resolved on
that branch. The diagnostic fix is partial and 10 other reports remain
open. Outside those 20, #973 also resolves a spelling difference from
the slice RFC and an unused import warning from the map experiment. None of the fixes is in the baseline [`6537054ed`][base].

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
| [LZ4 checked addition][checked-add-body] passes `check` and fails `build` | [Checked addition][polish] supplies signed and unsigned integer bodies. | [#893][893] already proposes the unsigned half, including `usize`. Reconcile those bodies and keep the signed cases. Other pending bodies can still surprise callers at build time. |
| [Failed proof shows `_` for both buffers or offsets][strategy-runtime-names] | [The diagnostic fix][polish] keeps the names of current reads in the written goal. The allocator sees `a + x <= b \|\| b + y <= a`. | A quantified index can still be `x20`. Facts about other values still need source names, versions and locations. |
| [A generic array repeat reaches length zero][zero-length-array-repeat] | [The zero-length fix][polish] avoids P0900 and evaluates the initializer exactly once. | Proving the contents of a nonempty repeat is separate. |
| [`self.index(key)?` in the generic map][try-generic-index-bound] | [The generic fix][polish] resolves `Try` despite an unrelated `K: Eq`. The successful index still needs a bound. | This covers the reported trait resolution failure. It does not infer a missing postcondition. |
| [JSON captures `snap!(a[..])`][capture-slice-expression] | [Full-slice capture][polish] captures a whole array or slice without a temporary loan. | Partial ranges and calling `.len()` on the result are separate. |
| `@Run(...)` versus `@(Run(...))` | [The application fix][polish] matches both forms by declaration and arguments, including inferring the whole application as a `Prop`. | Bare `@p` is handled separately below. |
| [Bare proposition names][proof-inference-named-propositions] | [The spelling fix][polish] matches `@p` and `@(p)` by the resolved binding. | A hole alone still gives P0281. The shadowing test keeps the original binding. |
| [Projected operands][proof-inference-projected-terms] | [The projection fix][polish] uses the checked field types in `h: @(p.x == p.y)` to resolve `exact(h)`. | A swapped result or different receiver fails. Reading a proof itself from a field remains open. |
| [Byte string as a slice][byte-string-slice] | [Byte string lowering][polish] passes `b"abc"` to `&[u8]` through an immutable array. The driver tests cover empty, zero and non-UTF-8 bytes. | Ordinary text still requires UTF-8. By-value byte-array expressions are outside this fix. |
| [Location of a failed proof step][proof-inner-expression] | [#973][polish] points to `prior(j, p, q)` and shows both propositions. The LZ4 mask failure names the hole and shows the assignment and required claim. Both sites follow line shifts in text and JSON. | A closure with several possible failing statements still uses the enclosing site. |
| [Generic proposition with a logical trait bound][prop-logical-trait-bounds] | [#973][polish] passes the interfaces of `K: Copy + Key` and its supertraits. The [map experiment](hashmap/DIARY.md#packaging-the-probe-witness) replaces a quantified witness with a private proposition. | The map still needs the hash law for equivalent keys. [#902][902] addresses that independently. |

## Four inference cases still to address

[Proposed RFC 0088](../design/rfcs/0088-proof-argument-inference.md#stated-propositions)
asks the checker to use a proof's **stated proposition** when resolving
a logic call. A caller should be able to write `exact(h)` when `h`
already says what is equal. The four cases below concern where the
proposition comes from. The [draft build][inference-build] checks
the explicit calls and negative controls. Inferred calls still need work.

| Argument | Baseline observation | Needed for a fix |
|---|---|---|
| [Lemma result][proof-inference-call-results] | `exact(give(x, y, h))` fails. A typed local works. An untyped alias can fail too. | Instantiate the inner signature before choosing the outer trait implementation. General propagation through aliases is a separate decision. |
| [Proof expression][proof-inference-proof-expressions] | `exact({ h })` and `exact(prove!(x == y))` fail. | Read the block tail or written goal. Keep block-local terms inside the block. |
| [Named facts][proof-inference-fact-names] | A name introduced by `if h: ...` or `let y # (h) = give(x)` needs help even though `exact<Nat>(h)` works. | Use the branch condition or instantiated `gives`, with the right snapshot. |
| [Proof field][proof-inference-proof-fields] | `exact(p.same)` fails. Supplying `Nat` exposes a second failure at field access. | Substitute the receiver into the declared field type and support the projection in logic. |

## Six further reports from the programs

| Problem | What works today | Status |
|---|---|---|
| [Returned proof in a larger expression][returned-proof-after-match] | `h(0)` checks. `sym(h(0))` gives P0300. A typed binding for either `h` or `h(0)` works. | The reduction needs neither `Option` nor `match`. The result of applying a quantified proof is needed before filling holes. Recheck the decoder separately. [RFC 0135](../design/rfcs/0135-contracts-as-parameters.md) explains the contract convention. |
| [Bounds disappear after a branch][branch-join-bound] | In the tree, assign `bounds = _;` in each arm. After the join it fails with P0312. JSON also split a short-circuit cursor update. | Explain the facts available at the join. [RFC 0042](../design/rfcs/0042-operand-facts.md) concerns the right operand, which is earlier. |
| [Matching an option inside a proof][option-match-proof] | The allocator uses `let Some(...) = ... else` and proves the other arm impossible. | [Proposed RFC 0076](../design/rfcs/0076-proof-by-cases-on-values.md) addresses explicit case analysis. Keep the explicit-goal reproducer as a test. |
| [Initial values of a repeated array][repeated-array-contents] | The allocator proves a `reset` loop. The checker sees `replicate` through the loan and knows the length. | Need a lemma or direct support for reading any in-bounds element of `replicate(n, v)`. |
| [Whole-array equality][compare-fixed-arrays] | Tree tests loop over elements. | `a == [1u32, 2]` gives P0300. The comparison APIs in [#893][893] and borrowed views in [#941][941] do not demonstrate that operator. |
| [Which assertion aborted a test][test-assert-locations] | Small named cases help. A two-assertion test reports `explicit abort`. | Include file, line and failing predicate in the report, including JSON output. |

## Which suggestions can share a solution?

This table covers the first five programs. The [archive](rkyv/) adds
one scenario with two proof blocks and a separate generator check.

These are design and workflow requests from the diaries, outside the
issue count above. The PR numbers distinguish work on a branch from
features available to a client today.

| Suggestion | Disposition |
|---|---|
| Make examples easy to find and copy | [#952][952] moves the collection to `examples/`. The [guide](README.md) gives agents and people a path from a public contract through its implementation to an independent caller. |
| Give captured slices the logical sequence operations | [RFC 0181][slice] in [#962][962] proposes `snap!(s).len()`, indexing, subranges and the other list operations. Today `model!(s).len()` checks. `snapshots(snap!(s))` extracts the element list from a snapshot that also carries size evidence. `snap!(s).len()` gives P0203. |
| Avoid writing `u8::model(read_at(xs, i, _))` | In a proposition over a runtime slice, `s[i]` already gives the modeled byte. With `xs: List<Snap<u8>>` the read returns an exact snapshot. RFC 0181 keeps that distinction. A lossy custom model cannot establish preservation of every field. General automatic conversion and a logical indexing trait are deferred. |
| Cut down the copy, prefix, frame and preservation lemmas | [#962][962] replaces the proposed family of helpers with `RangeEq` and three free lemmas. `compose` chains copies, `join` joins adjacent ranges and `at` recovers one element. Prefix extension is a join with a singleton. Use two reads and transitivity for the LZ4 relationship. An allocator fill and a cursor update still need their own value facts. |
| Discover lemmas through `h.` and reuse them across modules | [RFC 0182][methods] in [#970][970] generalizes the receiver sketch from #962. A library can attach checked methods to `@(Sorted(xs))` or `@(RangeEq(...))`. No general `Range` data type is required. Completion can list the public signatures. Neither the method checker nor completion ships in this proposal. |
| Stop repeating unchanged slice lengths | Accepted RFC 0176 on [#940][940] and the implementation on [#943][943] are open drafts. They address lengths at return and release. Retest loop invariants and joins separately. Length says nothing about which bytes survived. |
| Express a map with hidden storage | [#902][902] proposes `Hash` with a law for equal keys. [#941][941] works on borrowing and array views. The map still needs a public bridge from an array field's exact contents to its const capacity, or a proof using those views. |
| Make proof transport cheaper | `kept`, `written`, `subst`, `congr` and `trans` already work. Still wanted are a remainder congruence lemma, cursor lemmas and easier transport inside an existing proof type. [RFC 0120](../design/rfcs/0120-remove-rewrite.md) removed `rewrite`. Try library lemmas first. |
| Explain how to use a quantified fact | [RFC 0104](../design/rfcs/0104-proof-holes.md) bounds implicit work. [Explicit search](../design/rfcs/0144-by-search.md) also missed the map's `forall`. Suggest the relevant `#` binding and missing argument. For P0232 [#973][polish] now suggests a proof-returning helper when unpacking a witness. [RFC 0131](../design/rfcs/0131-let-takes-a-proof-apart.md) permits some destructuring without letting a witness escape. |
| Warn at check time about reachable pending std bodies | Open beyond `checked_add`. A caller may rely on a signature during verification and still fail to link a program. Identify the reachable function and the call site. |
| Make slow checks explainable | Stage timings exist. Still wanted are costs by function and obligation, the search time and a useful failure location. [Slow refusal after a sorted search](../issues/slow-refusal-after-a-sorted-search.md) is related. In [JSON](json/DIARY.md#cost-of-the-projection-proof) a warm rebuild reused 36 of 36 typed bodies and spent 1,633 ms in core checking. |
| Reduce repeated work | [#889][889], [#890][890] and [#899][899] merged improvements to dev checks, sharing and std parallelism. The JSON measurement above is a reason to measure unchanged core checking independently. It is not a prediction for a newer compiler. |
| Separate runtime regressions from proof cost | The [LZ4 diary](lz4/DIARY.md#runtime-and-checking-cost) records a change in the generated loop after extracting a helper. Inlining recovered the speed locally. Compare erased code and equivalent executable paths before attributing a change to proofs. |
| Make Rust differences easy to diagnose | `&mut` parameters already denote places (P0206). Ignoring a value requires `let _ =` (P0289). The map benchmark used inline storage because its defined `extern fn` could not require `Heap`. Document these patterns. They are distinct from the unsupported syntax above. |
| Let a human own a scenario and delegate only proof blocks | [RFC 0051](../design/rfcs/0051-module-specs.md) checks public contracts and theorem signatures. [Seven scenarios](PROGRAMS.md#reading-the-specs) use nine `todo` replacements. The [scenario check](PROGRAMS.md#checking-the-scenarios) now compares the surrounding bytes and tests each missing proof. Compiler enforcement and a first-class proof test runner remain open. |
| Detect a vacuous or weak spec | Independent client proofs work today. [All five diaries](PROGRAMS.md#field-notes) include a wrong implementation that still verified, such as rejecting every nonempty JSON query. Keep positive input classes, mutation checks and runtime oracles. The [mutation runner](check_scenarios.py) reproduces one such gap per package and checks the named client failure. It cannot find new gaps by itself. |

## Suggested order

See [the delivery plan](PLAN.md) for dependencies, regression tests and
the scope of each build.

1. **Make a returned proof as useful as a typed local.** Test nested
   applications, named facts and both projection cases before building
   method chains. `sym(h(0))` is the shortest example of the cost to a
   client. Fixing the spelling alone leaves this failure untouched.
2. **Try the three range lemmas in real clients.** Start with the tree's
   split and merge, then the allocator's untouched tags. Compare the code
   and check time with free calls and with the proposed receiver form.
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
[branch-join-bound]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/branch-join-bound.md
[byte-string-slice]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/byte-string-slice.md
[capture-slice-expression]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/capture-slice-expression.md
[checked-add-body]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/checked-add-body.md
[compare-fixed-arrays]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/compare-fixed-arrays.md
[option-match-proof]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/option-match-proof.md
[proof-inner-expression]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inner-expression.md
[prop-logical-trait-bounds]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/prop-logical-trait-bounds.md
[repeated-array-contents]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/repeated-array-contents.md
[returned-proof-after-match]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/returned-proof-after-match.md
[strategy-runtime-names]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/strategy-runtime-names.md
[test-assert-locations]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/test-assert-locations.md
[try-generic-index-bound]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/try-generic-index-bound.md
[zero-length-array-repeat]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/zero-length-array-repeat.md
[proof-inference-call-results]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inference-call-results.md
[proof-inference-fact-names]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inference-fact-names.md
[proof-inference-named-propositions]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inference-named-propositions.md
[proof-inference-projected-terms]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inference-projected-terms.md
[proof-inference-proof-expressions]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inference-proof-expressions.md
[proof-inference-proof-fields]: https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/issues/proof-inference-proof-fields.md
[polish]: https://github.com/nikhilgarg28/proverb/pull/973
[inference-build]: https://github.com/nikhilgarg28/proverb/pull/974
