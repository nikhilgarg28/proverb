# Specification findings from the Lean formalization

- **Kind:** task
- **Status:** open
- **Blocks:** final review of the language formalization on [#933](https://github.com/nikhilgarg28/proverb/pull/933) and its [design companion #951](https://github.com/nikhilgarg28/proverb/pull/951)

## Goal

Keep one review list of cases where formalization exposed a choice, missing
premise, conflicting requirement or questionable example. Retain resolved
cases and record the reason for the outcome. The linked issues contain the
counterexamples, alternatives and decision history. The
[decision register](../design/decisions/README.md) and accepted records
determine the language. A working interpretation here carries no authority.

Start with [open language questions](#open-language-questions) for cases
where the same input can produce different judgments. Review
[example conflicts](#example-conflicts), [decisions](#owner-decisions),
[working interpretations](#working-interpretations-and-authority) and
[implementation findings](#implementation-findings) separately. A conflict
in test expectations alone does not prove that two English rules contradict
one another.

## Open language questions

| Rules | What distinguishes the answers | Evidence or remaining choice |
|---|---|---|
| `perm.fungible`, `core.check.enter.pinned` | A looping `same` satisfies every return obligation vacuously. Two live counts can still differ. Core substitution needs agreement even without a call. | [Require independent evidence of agreement, prove termination, or restrict substitution](fungible-nonreturn.md). |
| `logic.transport`, `logic.eq.replace` | For `Pair<n, n>` and `n === m`, one proof can produce either `Pair<m, n>` or `Pair<n, m>`. | [Determine the replaced position](transport-repeated-arguments.md). Checking a selected position is already meaningful. |
| `fn.contract.determined`, `fn.contract.find` | Two explicitly passed arguments determine provably equal indices `x` and `y`. Exact lookup of an omitted third entry succeeds only for `C<x>`. | [Which argument fixes the index](passed-entry-index-order.md) when written order differs from signature order? |
| `gen.trait.perm.modes`, `fn.closure.needs.type` | RFC 0049 describes two associated types. The accepted RFC 0133 `Task` example declares just a mutable one. | [Which user traits must declare both](trait-permission-pair.md)? |
| `logic.fn.total.nested` | The recursive argument decreases to its list tail. A rejection also forbids changing a flag refined by a different match. | [Is that extra restriction intended](recursion-changing-another-argument.md)? |
| `logic.fn.total.group`, `core.check.generic-logic` | Calling a stored logical member can close a cycle. Merely storing an unused member creates a dependency only under one reading. | [Which references count](logical-member-values.md)? P0300 in the examples leaves this open. |
| `logic.strategy.equation` | Both arguments of `dot` decrease. At `dot(xs, Nil)` only the second has a known constructor. | [Which decreasing parameter controls opening](strategy-structural-position.md)? |
| `logic.strategy.steps`, `logic.strategy.equation` | At the same occurrence a known condition selects a branch and a named lemma folds the expression to an opaque call. The next goal differs. | [Priority and charging repeated replacements](strategy-simplification-order.md). |
| `logic.strategy.steps`, `logic.strategy.goal` | Learning facts in a batch or one at a time changes their order and which earlier facts can prove a later premise. | [Ordering and visibility of learned facts](strategy-simplification-order.md). |
| `logic.unfold.application`, `logic.rewrite.by` | A bare `unfold!` in an accepted module example returns a number where an equality proof is required. | [Clarify the proof position and repair the parent lemma](unfold-in-proof-slot.md). |
| `ops.using.order`, `elab.hold` | With periods `P, Q, P`, reversing distinct keys and scanning components from the right give different orders for ending periods. | [Order of begin and end calls between distinct types](period-call-order.md). |
| `core.check.apart`, `elab.element` | With four symbolic loans the third proof can be `ad` or `bc`. Both traversals cover every pair. | [Pair order and orientation for active holds](apart-proof-order.md). |
| `gen.impl.const` and omitted trait arguments | Inference before defaults is decided. Full expansion of a head such as `impl Mix for Fast` with `R = Self` lacks normative coverage. | [Earlier audit FE-4](consistency-audit.md#fe-4-generic-parameter-defaults-have-no-normative-text-the-lean-model-invents-five-rule-ids-and-departs-from-decision-2). Keep admitted, expanded heads separate from source formation. |
| `values.drop.fields-out`, `core.check.drop-def` | A destructor returning a whole receiver may leave a linear field live. Opening the receiver subjects each field to a check. | [Earlier cleanup question](drop-final-state.md). Specify explicit residual cleanup or its runtime operation. |
| `core.ctx.initialized`, `core.dyn.stuck` | Padding and inactive enum storage may be empty. Reading an empty active scalar is different. The unchecked interpreter can return an empty scalar. | [Which cells a transfer reads](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/issues/core-empty-read.md). The reproducer bypasses admission. |
| `core.dyn.erasure`, `core.sound.statement` | A deliberately misaligned store faults in Core outside the usual initial-state and trusted-contract premises. | [Decide which faults the erased interpreter must preserve](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/issues/core-faults-after-erasure.md). |
| `values.match.move`, `ops.pat.linear` | The bare fallback of a by-value match reuses the whole linear place. The source rule says every arm moves it. A constructor ignoring a linear part is a separate rejection. | [Should a bare wildcard preserve the place?](match-fallback-move.md) |
| `fn.contract.tail.branches`, `fn.contract.tail` | Both branches give `P(t)` and an independent `Q`. Only one gives an additional permission, so neither exports `t`. A proof mentioning it cannot leave. Does `Q` remain nameable? | [Interactions between the lists](contract-join-bindings.md#a-dependency-on-a-missing-permission). |
| `fn.contract.tail.branches`, `fn.contract.explicit.named` | Equal permission types in matching positions can have different public labels. The first branch fixes order. The rule about declarations does not identify a unique public label here. | [Which label can the caller use?](contract-join-bindings.md#different-public-labels) |
| `core.check.join`, `core.check.loop` | A handwritten signature lists both `p` and `p.x`, or lists `p.x` twice. Two independent names can stand for the same read. Source lists are disjoint. | [Reject overlap or define related binders](join-overlapping-places.md). |
| `elab.join`, `core.check.join`, `logic.version` | The type of `p.inner.data` mentions `p.inner.count`. Listing `p.inner` preserves the old term for `p.y`. Listing the whole local gives it a fresh projection. | [Which write reaches the join and how does the old fact survive?](join-nested-dependent-field.md) |
| `life.types`, `types.static`, `types.param.type`, `types.slice`, `text.str` | Chapter 10 permits `Ref<k, [u8]>`. The closed list of exceptions to P0263 excludes that very argument. The same issue affects references to text and mutable slices. | [Which declarations admit unsized referents?](unsized-reference-arguments.md) |
| `core.check.element`, `core.check.len` | Unsigned 64-bit endpoints 0 and 3 fit numerically on a 32-bit target. The executable range judgment restricts the type width. The declarative one omits this guard. | [Which operand types are admissible in Core?](core-index-widths.md) |
| `elab.table`, `core.check.replace`, `core.check.assign`, `core.syntax.none` | Both chapters cover an initialized plain field. One calls for replacement, the other for direct initialization. The latter requires emptying the place first. The existing `clear` has no chapter 13 rule, as CORE-7 also records. | [Which Core program is the canonical translation?](plain-place-lowering.md) |

## Example conflicts

These decided programs still need review. Changes to an example require
the owner's instruction even when the language rule is already clear.

| Rules | What the example actually tests | Review |
|---|---|---|
| `types.struct.dependent`, `logic.eq.replace` | Identical source has opposite expected verdicts. Both use 42. Only the rejecting question mentions 43. | [Dependent snapshots](dependent-snapshot-verdict.md). Ask for the extra false fact in the negative case. |
| `mod.vis.default`, `mod.vis.fields` | One private-field use is in the same module across files. The other uses a rejected visibility spelling. | [Two legacy field examples](litmus-field-other-file.md). Isolate privacy across sibling modules. |
| `types.param.discard` | `Vec` permits a linear element, a second case uses the old allocator interface, and an unmarked `Maybe<T>` fails before its payload test. | [Three generic Discard examples](assurance-arithmetic.md#2026-12-28-checking-generic-discard-obligations-for-pr-933). Isolate instantiation from cleanup. |
| `gen.trait.perm.modes` | Two generic `Mapper` calls omit the mutable slot in the library interface. | [Mapper examples](trait-permission-pair.md). Constrain it to unit or forward it. |
| `ops.using.key`, `ops.using.period.key` | Two packages still expect a lifetime per lend. RFC 0145 gives one lifetime to one head. | [Tuple key examples](using-key-examples.md). Ordinary scopes can still have distinct keys. |
| `gen.scope.tuple` | A lending pair can be entered directly but fails the ordinary generic `Scope` bound. | [Generic tuple example](using-key-examples.md). Separate direct lending from generic dispatch. |
| `fn.contract.find`, `gen.infer.known` | Older accepted calls infer missing generic arguments from available permissions. | [Existing migration task](generics-from-contract-entries.md). Exact lookup follows argument determination. |
| `values.open.join`, `values.match.move` | The generic enum rejection expects P0305. A nonplain scrutinee with a binding arm is consumed in both constructor arms, so the error would be on a subsequent use. | [Example](../litmus/core-case-consume/generic-enum-matched.reject.prvb), [migration record](chapter13-migration-expectations.md#matching-a-generic-enum), [move decision](../CHANGELOG.md#moves-on-some-paths-only-owner-decisions). |
| `values.match.move`, `values.open.borrowed` | The `pop` excerpt omits the definitions of `Stack` and `Node`. Its comment assumes the head stays whole on `None`. This works for a plain head. A nonplain head would need restoration in that arm too. | [Excerpt](../litmus/values-match/match-moves-per-arm.accept.prvb), [accepted rule](../design/rfcs/0074-subset-build-decisions.md). |

## Owner decisions

The dates and original answers are in the linked records. A decision
can have an outstanding RFC, fixture migration or implementation task.

| Rules | What needed clarification | Decision and follow-up |
|---|---|---|
| `gen.assoc`, `types.class.copy` | Core recorded both class flags independently for `type Item: Copy + ?Discard`. | [Reject the declaration](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/issues/associated-copy-and-relaxed-discard.md) even with no uses or implementations. [Fix #939](https://github.com/nikhilgarg28/proverb/pull/939). |
| `gen.impl.const`, `gen.impl.coherence` | Counting written occurrences versus expansion treated a square alias differently from a direct repeated parameter. | [Allow both spellings](../design/decisions/const-impl-equality-after-selection.md). Require bare arguments and test equality after selection, with no fallback. [Issue](const-head-aliases.md) and [proposed RFC 0195](../design/rfcs/0195-repeated-const-parameters.md). |
| `gen.std.logical`, `gen.std.tuple-impl` | The tuple proof needs comparison cases. The trait example and library differed on who supplies them. | [Keep `le_decidable` on TotalOrder](../design/decisions/total-order-supplies-comparison-cases.md). [Comparison issue](logical-order-cases.md), RFC 0179. |
| `gen.scope.tuple`, `ops.using.needs` | Separate shared and mutable entries for the same journal would require two places, while combining them permits one. | [Keep known overlap in NeedsMut alone](../design/decisions/tuple-scope-combines-known-needs.md). Unknown overlap stays abstract. [Scope issue](scope-tuple-needs.md), RFC 0196. |
| `perm.charter`, `fn.contract.determined` | Creating an unrelated spare share cannot change the asset inferred from an unchanged explicit argument. | [Keep both cases](../design/decisions/charter-spare-examples.md). The unchanged call succeeds and an explicit mismatched key fails. [Reader issue](charter-spare-verdict.md). |
| `ops.statement.result`, `perm.deed` | A repeated shared call discards an ordinary proof. The P0300 expectation described a translation limitation. | [Accept the repeat](../design/decisions/charter-discarded-proof.md) and keep the linear-result rejection. [Verdict](charter-discarded-proof.md) and [translator task](charter-proof-translation.md). |
| `types.class.phantom`, `types.enum`, `mach.value.size` | Zero-byte Phantom layout conflicts with a required runtime tag. A field test alone also admits distinguishable variants. | [Omit the tag](../design/decisions/phantom-enum-tag.md) for a qualifying derive with zero or one variant, Phantom fields and no explicit representation. [Layout issue](phantom-enum-tag.md), RFC 0197. |
| `fn.entry.roots`, `trust.abi.definition`, `trust.abi.callback` | The old foreign-entry rejection and root-creation table predate the fresh grant in RFC 0134. | [Caller retains authority](../design/decisions/foreign-root-authority.md). The boundary supplies a fresh instance by value per invocation. Reject a borrowed root and pass no hidden C arguments. [Entry issue](foreign-entry-root-grant.md), RFC 0198. |

## Working interpretations and authority

These are reviewable readings of the cited texts or limits of the proof.
They are separate from the owner's decisions.

| Topic | Reading used in the proof | Check against |
|---|---|---|
| `logic.kept` | Require a written template when a proof is carried across iterations. A local branch join can use the template recovered from a typed initializer at the current versions. The unannotated example has no loop. | [Chapter 5](../spec/05-logic.md#proofs-that-are-kept), [the unannotated case](../litmus/logic-kept/kept-proof-of-an-element.accept.prvb) and [the declaration proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/KeptProofInit.lean). |
| `logic.kept.deed`, `perm.index-eq` | Chapter 5 points to chapter 8's implicit equality holes. For ordinary structs under chapters 80 and 120, only explicit transport can change an index. The proof treats these as separate inputs and requires the entire result type. | [Chapter 80](../spec/80-proposed-permissions-as-structs.md), [chapter 120](../spec/120-proposed-without-rewrite.md) and [the two judgments](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/KeptDeedWritten.lean). |
| Logical recursion and drop | Old introductions implied a decision was outstanding after acceptance. Use the accepted revision tables for the affected clauses while tracking older text separately. | [Chapter 33](../spec/33-proposed-recursive-logical-types.md) and [chapter 49](../spec/49-proposed-drop-contracts.md). |
| `gen.impl.const` | The old array discussion includes fixed-length overlap. RFC 0138 forbids a fixed length in an implementation head. A function may still take a fixed-length array. | [Array chapter](../spec/array.md#const-lengths-in-implementation-heads) and [chapter 138](../spec/138-proposed-constants.md#const-parameters). |
| `perm.charter` | The all-assets invariant includes empty assets and discard. A proof of that invariant cannot alone establish historical freshness or prevent a defining module from forging a sealed value. | [Trust table](../design/TRUST.md) and [module trust question](deed-forging-in-defining-module.md). |
| `ops.as.value` and arithmetic | Keep the earlier checked-arithmetic clauses as historical evidence. Their range calculations do not license inserting an extra runtime test under the proved conversion rules. | [Assurance migration](assurance-arithmetic.md) and [clause ledger](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/clauses.json). |
| `elab.loop.writes`, `logic.facts.loop-exit` | Distinguish an entering fact from a new proof of the same proposition. Writing `a` on a path back invalidates an old `!(a || b)`. The false test establishes it anew. Writing `a` in `else` invalidates that proof, while writing an unrelated local preserves it. The two examples agree under this reading. | [Loop writes](../spec/132-proposed-loop-writes.md), [checked pair](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/WrittenExtra.lean). |
| Error order | Different legal schedules can expose different justified errors. Each must reject the original input. Successful schedules must agree on the full output. | [Stage and schedule contracts](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/README.md). This is the owner's validation criterion. If both entry and a back edge are stale, [the kept-binding check](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/CarryGate.lean) reports entry first. Either failure requires rejection. |
| `elab.join.value`, `logic.facts.exits` | A write on either branch to an existing place with content at both jumps supplies a conditional equation. A new `let result = if …` binding supplies no such write. In the maximum example both bounds hold mathematically, but neither proof is automatically shared. The minimum variant also has a numerical counterexample. | [Maximum](../litmus/logic-facts/shared-proofs-join-condition-variant-2.reject.prvb), [opposite branch order](../litmus/logic-facts/shared-proofs-join-condition.reject.prvb), [M1-506](chapter13-migration-expectations.md), [decision to carry proofs explicitly](dependent-pairs.md). |
| `fn.contract.tail`, `values.open.owned` | Differing lists stay in their branches. This is subject to ordinary cleanup. A whole linear permission still cannot be discarded. A call used as a statement leaves its permission in the inner block. | [Earlier owner decision](../design/decisions/differing-branches-drop-permissions.md), [linear Ticket example](../litmus-packages/contracts-as-parameters/statement-gives-nothing-outside.reject.json), [cleanup proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/TailPipeline.lean). |
| `fn.contract.tail.branches`, `logic.facts.exits` | The first reaching branch is the first in source order. The write exclusion compares distinct reaching paths. A sole reaching arm has no other type to compare with. The result still has to be readable where it is used. An anonymous fact about a hidden local can survive via a checked substitution without exposing that binder. | [Branch rule](../spec/135-proposed-contracts-as-parameters.md#what-leaves-a-block), [returning arm](../litmus-packages/contracts-as-parameters/match-passes-on.accept.json), [unnamed evidence](../litmus-packages/contracts-as-parameters/facts-cross-as-today.accept.json). |
| `fn.contract.tail.branches`, `ops.loop.gives` | A list on a loop exit belongs to that loop. Check the outer function's returned annotation separately. The proposed labeled block rule has its own boundary. | [Loop exits](../spec/40-proposed-loop-exits.md), [proposed labels](../spec/97-proposed-loop-labels.md). |
| `elab.join`, `elab.loop.writes` | Count writes on paths to this merge. A return does not write a later join. A loop top sees paths back, while the exit also sees paths out. Keep effects of scope cleanup on the path. | [Loop writes](../spec/132-proposed-loop-writes.md), [path proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/JoinReach.lean). |
| `core.check.join`, `core.check.loop`, `values.open.join` | Compare states after required cleanup. Only a free plain local can merge a remaining mixed whole and moved state as unavailable. The head requires agreement. A transfer to an outer loop travels through the inner loop. | [Plain locals](core-plain-locals-at-join.md), [loop exits](loop-exit-moved-on-one-path.md), [nested control](core-continue-to-an-outer-loop.md). |
| `elab.join`, `logic.kept`, `logic.kept.loop` | A stale entry can cross a branch with its saved values. For each read that is stale on any arriving path, introduce a historical argument before the kept proof and supply it on every incoming jump. The proof can be refreshed before use. A loop head still requires the current template at entry and on every back edge. | [M1-507](chapter13-migration-expectations.md), [accepted repair](../litmus/logic-kept/kept-past-values-at-join.accept.prvb), [rejected use](../litmus/logic-kept/kept-in-match-arms.reject.prvb). |
| `elab.join`, `logic.facts.exits` | Anonymous propositions use structural comparison after resolving result identities. The model fixes positions by first occurrence in the given histories, independently of checking order. This is a numbering convention. Named entries and anonymous propositions remain separate. | [Decision 6](m1-owner-decisions.md#6-common-facts-at-ordinary-joins), [elaboration](../spec/14-elaboration.md). |
| `elab.join`, `elab.loop.writes` | RFC 0132 changes which **place writes** count. The adjacent kept binding clause still says assigned in some branch. For a reachable join, list an outer binding assigned even on a leaving branch, but require arguments only on paths that arrive. For a join with no arrivals, emit no continuation. | [Revised rules](../spec/132-proposed-loop-writes.md#revised-rules), [original paragraph](../spec/14-elaboration.md). |
| `elab.join`, `ops.loop`, `perm.root` | A negative loop example fails inside its helper because `abort!()` has no `Abort` argument. This earlier error does not test the break. Keep the example and also check the hypothetical exit with one moved permission and one whole. | [Original rejection](../litmus/perm-record/owned-permissions-loop-backedges-variant-3.reject.prvb), [control targeting a continue](../litmus/perm-record/owned-permissions-loop-backedges-variant-2.reject.prvb). |
| `core.check.element`, `core.ctx.unsized` | The common list of operations mentions copying. Intersect it with ordinary type and mode rules. A copyable element can be copied. A range is a slice and cannot itself be copied by value. Neither kind can be moved out. | [Core sequence projections and unsized places](../spec/13-core.md), [slice type](../spec/02-types.md). |
| `types.slice`, `core.ctx.unsized`, `life.types` | A shared or exclusive borrow of an unsized place is distinct from owning the place. Given an already admitted `Ref<k, [T]>`, its accessor yields a held place. Handle formation is open above. The paired rejection marks a shared packet accessor, before slicing. RFC 0052 also explicitly admits `Static<[T]>` and its shared `get` result. | [References](../spec/10-lifetimes.md#types), [static data revisions](../spec/52-proposed-static-data.md), [accessor examples](../litmus/fn-accessor/shared-accessors-generic-records.accept.prvb). |
| `core.check.element`, `core.check.call.part`, `core.check.alias` | A covering array range is decided on resolved terms at formation. Substitution at a call cannot retroactively turn an ordinary range in a contract into a covering one. A whole slice has the same length through nested views without the array-specific identity shortcut. Partial splices and an outer symbolic index may need a theorem to recover facts. | [RFC 0106](../design/rfcs/0106-whole-array-loans.md), [earlier owner decision](../design/decisions/covering-range-has-array-contents.md), [whole slice example](../litmus/types-slice/whole-range.accept.prvb). |
| `types.slice`, `core.check.len`, `types.array` | The `usize` limit counts elements, including zero-sized elements. The separate storage limit counts bytes. At Core observation a closed array length has already evaluated to its value, while a parameter retains its identity. | [Length decision](../design/decisions/slice-lengths-are-usize.md), [const arguments](../spec/138-proposed-constants.md). |
| `text.str.valid`, `text.bytes`, `text.mut` | Read “tests” as an exact UTF-8 test. Its public success implication alone would also allow failure on valid input. A caller of `str::from` needs a proof even on valid input. A method through `&mut str` must preserve validity on its entire domain, including unchanged byte length. For example, replacing `é` by `ok` can change the character count. | [Text contract](../spec/15-text.md), [Core place contents](../spec/13-core.md), [exact decoder proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/ViewDecode.lean). |
| `text.slice`, `core.ctx.unsized` | Source slicing of text uses a boundary-checked library operation. It does not introduce a direct Core range place on a `str`. Only the shared library byte view can be indexed in this way. | [Boundaries](../spec/15-text.md#boundaries), [Core places](../spec/13-core.md). |
| `text.search`, `text.slice`, `text.boundary` | The logical definition of `occurs` compares a byte interval with `encode_utf8(c)`, a byte sequence. Reading this as the source text slicing operation would require proving the very boundaries `occurs_bounds` promises. The byte reading derives both boundaries from the match, including at non-ASCII characters. | [Definition](../spec/15-text.md#boundaries), [proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/TextFind.lean). |
| `text.search`, `syntax.expr` | RFC 0028 corrects the printed dot quantifiers to bars. The two attributed examples check that spelling only. Keep separate evidence for the earliest match, failure and the two legal slices of the line. | [Grammar revision](../spec/30-proposed-surface-grammar.md#revised-rules), [bar example](../litmus-packages/surface-grammar/quantifier-spelling.accept.json), [dot rejection](../litmus-packages/surface-grammar/quantifier-dot.reject.json). |
| `text.compare`, `gen.std` | Equality, ordering and the hash trace observe the original bytes. The rule inherits byte-slice event framing. It does not choose a framing or require unequal strings to have distinct traces. | [Comparison](../spec/15-text.md#boundaries), [trait contracts](../spec/07-generics.md). |
| `core.check.element`, `core.check.case`, `core.check.call.part` | Permission to branch by borrow still requires an enum. A slice range itself cannot satisfy that premise. The direct element place cannot be unpacked even if a dependent field would require opening. A separately held name is checked under the hold rules. | [Core cases, holds and projections](../spec/13-core.md). |
| `values.element.move`, `mach.assign`, `core.check.replace`, `elab.element` | The comment in the positive assignment case says the old element drops first. The accepted rule installs the replacement first. Core replace also evaluates the operand before its index operands. The older source question about when to evaluate index expressions remains distinct from the order of storage and destruction. | [Example](../litmus/values-element/assign-element.accept.prvb), [owner decision](../design/decisions/assignment-installs-then-drops.md), [Core operand order](../design/rfcs/0067-replace-in-place.md), [older source question](indexed-assignment-evaluation-order.md). |
| `core.check.call.part`, `core.check.element` | An old fact alone cannot restrict the fresh variable. The unchanged sibling still projects to its old term. Re-reading a symbolic update may need a list theorem even when the indices match. Different terms do not prove different values. | [Content terms](../design/rfcs/0106-whole-array-loans.md), [history proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/PartHistory.lean). |
| `core.check.call.part`, `core.check.merged`, `values.open.assign`, `values.drop.call` | RFC 0049 overrides an ordinary sibling reading for Merged components. For an assignment, separately check the destructor in the updated context even if its old value has Discard. The later install-before-drop decision supersedes RFC 0067’s old field order. | [Amendments](../spec/49-proposed-drop-contracts.md), [assignment order](../design/rfcs/0082-machine-model.md). |

## Implementation findings

These discrepancies do not by themselves establish a contradiction in the
language. A linked fix identifies the work, independently of merge status.

| Case | Observed behavior and follow-up |
|---|---|
| Core integer annotations | Unsupported or target-mismatched widths escaped admission. [Fix #934](https://github.com/nikhilgarg28/proverb/pull/934). |
| Word-sized identity casts | The classifier compared the same word type at two target widths and admitted an extra proof slot. [Fix #935](https://github.com/nikhilgarg28/proverb/pull/935). |
| Structural class depth | Nested arrays and tuples spent a declaration-expansion budget. [Fix #937](https://github.com/nikhilgarg28/proverb/pull/937). Nominal wrappers still have a [separate limit](consistency-audit.md#core-21-fuel-caps-in-type-traversals). |
| Inherited bounds | Several branches converging on one parent could hide a further ancestor. [Fix #942](https://github.com/nikhilgarg28/proverb/pull/942). |
| Array implementation heads | Checking elements but skipping lengths admitted forbidden fixed values. [Fix #946](https://github.com/nikhilgarg28/proverb/pull/946). |
| Share transport | With two changed indices and one proof the front end reaches Core and reports P0907 instead of a source mismatch. [Diagnostic task](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/issues/kept-permission-transport.md). |
| Loop exit cleanup | A loop with one break that moves a droppable local and another that leaves it whole should drop the latter value before the join. [Existing compiler report](loop-exit-moved-on-one-path.md). |
| Lean lookup and axiom audit | The existing Core local lookup imports classical choice transitively through Lean's ordered String instances. The new generic replacement decisions have a separate constructive check. The [Core specialization](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/ReplaceCore.lean) has an [additional dependency check](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/TransformationTests.lean). This does not imply any source language law of excluded middle. |

## Verification and scope

During the review of each new group of rules, compare the changed issues,
decision files and proof notes with this list. Include an explicit entry
when a proof adopts a reading, even if there was no owner question. When
a question is resolved, retain its example and link the deciding record.
A changed status in the source issue takes precedence over this index.

The [proof ledger](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/clauses.json)
and [interaction register](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/interactions.json)
track unfinished proofs separately. This task covers findings encountered
during formalization. The [earlier repository audit](consistency-audit.md)
and [provisional rules](provisional-rules.md) retain independent worklists.

## Log

### 2026-12-29, PRs #933 and #951

Consolidated the findings through the kept-proof judgments, including
previous decisions, unsettled alternatives, evidence from the examples
and the separate implementation work. The first review compared the
issue and decision files changed in both branches with the proof notes.

### 2026-12-29, loop elaboration

Recorded how the false condition can supply fresh evidence after a
write on an earlier pass. Recorded the diagnostic choice when entry
and a back edge both fail the kept-binding check.

### 2026-12-29, arrival states and by-value matches

Separated the old generic enum verdict from the new question about
bare fallbacks. Recorded the missing type assumptions of the stack
excerpt and the existing loop-exit cleanup report.

### 2026-12-29, conditional join contents

Recorded the distinction between an assignment to an existing place
and naming a new expression result. M1-506 explains why the latter
still needs explicit evidence even when both branch inequalities hold.

### 2026-12-29, block and branch contracts

Added the dependency and public label questions. Recorded the scope of
the existing cleanup decision, single reaching arm and anonymous evidence
readings alongside them. All decided example files remain unchanged here.

### 2026-12-29, Core joins and loop headers

Added the two signature questions and recorded the scope of loop exits,
write paths, cleanup and nested transfers. Source disjointness is proved
separately from the unresolved formation of handwritten signatures.

### 2026-12-29, saved proofs at branch joins

Recorded how a stale proof crosses an ordinary merge, how anonymous
propositions get parameter positions and which paths generate arguments
for assigned bindings. These readings leave the loop head check intact.

The loop permission example with a missing abort capability is recorded
separately from the hypothetical verdict on its exit.

### 2026-12-29, slices and array views

Recorded the intersection of projection and unsized-place restrictions,
the two kinds of handles, and when the array coverage test takes place.
These use existing decisions. No verdicts were changed.

### 2026-12-29, library reference arguments

Separated the conflict over admission of a reference type from the rules
for using the place it yields. The negative accessor fixture tests the
access mode on a record. It provides no negative evidence on sizedness.

### 2026-12-29, length and text obligations

Recorded the distinction between element and byte bounds, the strength of
the UTF-8 check and the source/Core distinction on text projections.
The coverage report on #933 now distinguishes a proved conflict on a
specific reading from an open question and from positive joint evidence.

### 2026-12-29, character boundaries and search

Recorded the distinction between comparing a logical byte interval and
slicing text in source, the corrected quantifier spelling and the scope
of the comparison rule. No decided program or expected outcome changed.

### 2026-12-29, Core sequence operands

Recorded the endpoint type discrepancy, the intersections with case and
unpack, and the stale assignment comment. Kept expression evaluation,
Core operand evaluation and destruction order separate.


### 2026-12-29, assignment lowering

Linked the missing clear statement to the older consistency audit and
recorded the distinct output programs prescribed for a plain field.
Recorded the effect of the contract amendments on assignment and loans.
