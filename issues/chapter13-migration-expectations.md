# Align the Chapter 13 migration fixtures with the recorded decisions

- **Kind:** task
- **Status:** open
- **Blocks:** removing the two exceptions from the source acceptance gate
- **Rules:** `logic.facts.loop-exit`, `ops.loop.gives`, `values.match.move`, `values.open.join`, `core.check.case`

## Goal

Reconcile two decided examples with the later owner decisions in a
design PR. Keep the build gate explicit about the discrepancy until the
owner authorizes the fixture changes.

## Owner review ledger

Keep one row per disagreement over accepted programs, proof obligations,
diagnostic meaning or test changes. Record the implementation even when it
disagrees with the intended rule. A passing suite does not close a decision.
The [retirement log](retire-pre-chapter13.md) tracks implementation coverage
separately. Add new rows here and append dated changes to the log.

| ID | Review item | What PR #242 does | Remaining review |
|---|---|---|---|
| M1-01 | [Owned Alive](alive-linearity.md). The old std declaration permitted discard despite P0311 and the legacy rejection. | 2dcacfd2 declares Alive linear and uses the general P0311 diagnostic. Three tests transfer through required trait methods. | **Decided.** New exit regressions passed in CI at 02c8ca05. Audit remaining consumers and align the chapter 10 listing separately. |
| M1-02 | [Loop exits](#loop-exits). Chapter 5 and the later owner decision differ. | Reversed 5fb511b0. Only written loop contracts export facts. The original breakless example is a recorded P0312 gap. An explicit-contract variant exercises seven conditions. | **Open alignment.** Check the package rejection and reconcile the rule and both examples. |
| M1-03 | [Generic enum match](#matching-a-generic-enum). A decided rejection predates the move decision. | dcd36a2d consumes all arms. The driver explicitly expects acceptance and tests P0310 on subsequent use. | Align the example in design. Check exact payload drop counts. |
| M1-04 | [Permission selection](../design/rfcs/0003-fungible-contracts.md). Chapter 4 still requires uniqueness. | 5a1b894e follows chapter 18. Resolve the lifetime first, then prefer the newest available unnamed match before named matches. The old ambiguity example omits an index and still fails. | Align chapter 4 and the example's stated reason. |
| M1-05 | [Arithmetic guarantees](assurance-arithmetic.md). Two legacy positives depend on missing overflow evidence. | The driver previously added a guarantee in memory for a second check. Removed that substitution. Require exactly the two named gaps on untouched inputs, with P0312, line and width. | Review both contracts before changing decided inputs. |
| M1-06 | Implicit opening of logical bodies in runtime tests. | 22b345b7 adds explicit proofs to four compiler fixtures with owner approval. Two related fixtures keep the selected Total operation explicit in their definitions and contracts. | Review the six fixture diffs. No implicit opening rule added. |
| M1-07 | A branch moves a value on one path. An older test expected rejection at the join. | 476bbbba follows RFC 0074, drops only the retained value and rejects a subsequent use. | Check the drop and use controls when retiring old tests. |
| M1-08 | Wrong proposition versus missing proof. | The nested proof regression expects P0200 for supplied evidence of a different proposition. Missing evidence remains P0312. | Diagnostic distinction only. |
| M1-09 | Written logical arguments were treated as inference holes. The old default-member fixture also kept the override. | Preserve the explicit index and reject a deed for another asset. Exercise an actual empty implementation as well as an override. | Verified in 36c06f3d. Both implementations erase and return 42 across all three backends. |
| M1-10 | [Constructor facts](partial-equiv-constructor-facts.md). The example supplies runtime equality without model equivalence. | 9be68ff3 adapts PartialEquiv from #254 without ExactEquiv. The driver checks P0225 on the original and accepts a temporary copy with a model derive. | **Open decision.** Require a derive or a written relation for this example. |
| M1-11 | [Borrowed patterns](borrowed-pattern-spelling.md). Chapter 31 uses an explicit star where the place rules omit it. | Retained ordinary place syntax and P0206 for dereferencing a scalar. Tried the four examples without stars in scratch files. Only the guard passed in that probe. | **Open decision.** Settle the spelling independently of slice and ownership support. |
| M1-12 | [Source prelude](pow2-source-prelude.md). Proof examples use unqualified pow2, absent from the fixed source prelude. | Left the prelude and target discovery unchanged. Explicit targets and imports in scratch copies passed 28 positives and located all 18 negatives in the expected file. | **Open decision.** Choose imports or a prelude entry and align package roots separately. |
| M1-13 | The new empty boolean case fixture expected a missing-arm error, but moved a Copy operand. | 2d745022 copies the boolean. The original target rule stays `core.check.case`. The generated example previously stopped at `core.check.move`. | Verify the Lean executable and both exports. |
| M1-14 | The [use keyword package](../litmus-packages/rust-spellings/use-keyword.accept.json) expects acceptance, but adding two calls to one requires an overflow proof. | 4b662f6a checks P0312 at the addition. It gives one a result guarantee in a scratch package and requires the import to work. | Reconcile with the other arithmetic examples without making function bodies transparent. |
| M1-15 | A mixed model capture fixture stopped after a frontend error, masking two flow errors. | 8fc9d3ba separates P0220 from the P0310 and P0303 flow checks. bd6b9519 tests malformed Nat arguments at their P0201 diagnostic and expects one owner mismatch instead of two. | Verify the split cases and code locations under CI. |
| M1-16 | A C struct was marked internal during direct Core erasure without a publication map. | a02e953a preserves the checked C layout even without an exported spelling. | Verify all three representation policies for Wire. |
| M1-17 | Comparing the captured model of a reference to a reference against a number failed based on which side was written first. | 6d5ecdde projects an explicit capture of a runtime struct or enum to its declared model before establishing the other operand's expected type. | Verify the nested reference and unrelated-loan controls. |
| M1-18 | Ten programs reached checked Core after a return had silently removed a proof, rewrite or logical call from the continuation. | During typed tree emission, reject unreachable evidence at its source site. Check the ten diagnostics, reachable branch evidence and ordinary dead code separately. | Keep the existing unsupported diagnostic pending a decision on checking proofs in unreachable code. |
| M1-19 | A proof annotation on an initializer returning from both branches prevented translation, even though no value reaches the binding. | Preserve the written proposition and lower the diverging expression for its runtime exits before handling proof or permission bindings. | Verify the nested generic control returns 42 under both profiles and backends. |
| M1-20 | A proof closure could annotate an unused quantified variable with a different type. Elaboration silently replaced that type with the expected domain. | Compare the checked logical carrier to the quantifier domain before entering the body. Emit P0200 at the parameter. Implication hypotheses still take their proposition from the goal. | Test Nat and bool in both directions with matching controls. |
| M1-21 | Six archived programs use the superseded spelling `final(x)` in mutable contracts. | Exercise the exact six IDs in `mutable_final_spelling_migrations` with only `final(` replaced by `final!(`. Each must still return 42 in all four configurations. Keep the originals in the frozen denominator. | Report these separately from unchanged successes. The build does not introduce a second spelling. |
| M1-22 | The accessor translation rejected a named mutable result in `final!`, bound every fact on yield and lost facts on release. | Recognize a single named exclusive result. Record the two binder counts as a caller dependency. End the inner scope before binding the facts established at release. | Test both times, three wrong claims and a warm edit moving a fact between times. Six older examples still have proof failures on enum payloads or unreachable arms. |
| M1-23 | Lean's byte round trips now copy the intermediate array. Five old exports still moved it. | Regenerated from the existing Lean definition and preserved all five move cases byte for byte in `compiler/crates/core/tests/byte-moves`. Assert their printed form and exact rejection separately. | Check the generated directory against a clean export. |
| M1-24 | I initially treated the two explicit openings in 7f242 and e0536 as permission to convert a later goal. That overlooked `logic.eq.use` and `logic.rewrite.compare`. | Removed automatic transport along arbitrary proposition equalities and confined openings in a rewrite to that step. Require P0312 on both originals and six mutations. Explicit rewrites in the right order succeed. | The integer template relied on the same implicit step for nine always-true preconditions per type. Made those rewrites explicit and regenerated through the existing std tool. |
| M1-25 | Frozen 61974 proves the negated condition outside a block containing a breakless loop. | After reversing 5fb511b0 the original fails at the missing fact with P0312. | Ten archived positives across four primary origins also need explicit exit facts. The nine newly rejected and one already rejected inputs remain in the raw counts. |
| M1-26 | An enum declared `!Discard` lost its own obligation in Chapter 13. The checkers looked only at the payload types. | Carry the linear flag through Core, its JSON and both printers. Rust and Lean reject implicit discard, borrowing followed by discard, and contradictory plain cleanup. An explicit consuming case succeeds. | All four new exports agree with Rust. |
| M1-27 | Automatic cleanup consumed whole linear enums by generating a moving case. Copy payloads also obscured explicit consuming matches. | Diagnose P0311 for implicit disposal. Keep the parent intact for a guarded Copy binding until the guard succeeds. A failed guard leaves it available for the fallback. | Exercise ignoring, wildcard, borrowing, explicit match and transfer. Check the archived guard program on both backends. The named guard proposition in f3ac2 needs independent review. |
| M1-28 | Model and snapshot reduction hid unsatisfied nominal requirements in 09819, 547a1 and af767. | Visit signature parameter and result applications before reduction. Ask the existing selection query for the instantiated requirements and report P0225 for missing evidence. | Test concrete and abstract arguments with and without Copy under raw, model and snapshot types. Audit remaining type positions and applications outside the selection query's fragment. |
| M1-29 | The original linear-payload-not-dropped example passes a possibly linear T to Maybe, which requires Discard. | Keep the decided source unchanged. Pin the earlier P0225 on line 7. A separate declaration relaxing the enum parameter reaches P0311 in the body. | Reconcile the original mark with types.param.discard when reviewing litmus decisions. |
| M1-30 | A parenthesized index on a trait qualifier was silently ignored in 5ff509. An explicit receiver unrelated to its owner passed in 161db6. | Reject a trailing argument list with P0201. Stop before emitting a different receiver without Deref evidence. | This receiver check is a conservative unsupported diagnostic. Support for custom Deref receivers still needs evidence from selection. |
| M1-31 | The parser treated negative classes as positive obligations in c9d43 and e461a. | Reject negative bounds at the bang, including in where clauses and supertraits. Preserve declaration derives and relaxed bounds. | The default argument case af1ae is separate. Review whether that default must be implemented or rejected. |
| M1-32 | Five execution fixtures used equations as implicit rewrites. | Write the rewrites in assurance-members, lemma-calls, member-models, opaque-indices and restated-contracts. Explicitly establish the two concrete member facts before calling. | Keep the original runtime calls, profiles and exits. |
| M1-33 | The consuming match now rejects f3ac2 when its proof reads the moved parent. | Record agreement on rejection only. The guard fallback in be1d6 runs on both backends. | Core still catches f3ac2 with P0900. Give a source diagnostic for the read and check the named evidence independently. |
| M1-34 | A declaration could assume an impossible concrete requirement in 24f181. | Check fully determined trait applications from function where clauses with the existing solver in an empty scope. P0225 rejects the missing implementation even on an unused function. | Positive controls supply the implementation or leave the choice to a generic caller. Applications outside the solver fragment and non-function declarations still need review. |
| M1-35 | Core accepted arithmetic conversion where gen.trait.contract requires matching source structure in 6e25f and ffd4d. | Reject mismatched operators, literal values and ordinary parameter positions before conversion, allowing parameter renaming and parentheses. Compare each sibling even when another expression needs a witness. | The source pass is partial. Calls, projections and explicit openings still rely on the witness and Core. Review one-layer restatement versus arbitrary conversion at those sites. |
| M1-36 | An explicit runtime type argument could be used for a Logical parameter because its image had already replaced the source type in 12775. | Check written arguments before lowering. Preserve the distinction between a runtime scalar and its model or snapshot. Apply the same test to defaults, data applications, function calls and trait arguments. | Inference, unresolved projections and aliases need further review. Never infer a runtime argument from a reduced logical image alone. |
| M1-37 | The class supertrait in 67b349 was dropped. A move-only implementation of RequiresCopy was then accepted. | Use the existing representability check on trait declarations themselves, including unused ones. Diagnose unsupported prerequisites with P0225. | Do not implement new class supertraits in M1. Named supertraits still check. |
| M1-38 | 026921 used a decidable natural equality in a logical conditional. The old elaborator stopped before checking the branches. | Keep the acceptance. Prove the two distinct results after explicit rewrites and reject both incorrect results with P0312. | This decision covers an equality with an available decider only. |
| M1-39 | The legacy path stopped at a header contract in ded4b4. | Keep source checking separate from binding. On the unchanged input, both C and Cranelift builds must report P0901 naming read_sensor. | No executable may be produced from a trust marker alone. |
| M1-40 | The old path refused the generic model in 5ec2aa and the default in af1aec. | Keep both acceptances. Prove the model result, reject a false result and require the Copy bound. A partial argument list with a logical default works. Removing that default or giving a runtime type fails. | Tests exercise the use of these signatures as well as their declarations. |
| M1-41 | The legacy elaborator did not support the wrapped receiver in 471c47. | Keep acceptance. A concrete caller uses the default, then the wrapper's override. Replacing the override with the same dispatch recursively is rejected. | The recursive variant gets an unsupported recursion message. Improve the source diagnostic. |
| M1-42 | New signature diagnostics masked the intended trust and trait-value checks in compiler fixtures. | Relax the wrappers' type parameter to allow linear arguments. Preserve the original trust and hidden-binder diagnostics. In three dumps remove only obsolete ok proof locals from integer templates. | The decided constructor-facts litmus also supplies a possibly linear T to Opt requiring Discard. Retain the decided file and record both P0225s. Review the declaration and its separate comparison requirement. |
| M1-43 | An isolated Lifetime identity (88b3f0) passes. Forwarding its result through another runtime call stops at a logical temporary assignment. A bare Logical generic (a5ae3c) can be duplicated as a pure value. | See M1-44 and M1-45. Neither isolated acceptance establishes correct treatment of permissions. | Distinguish passing an erased logical result from assigning to a place. Check whether a logical parameter can denote a permission before admitting pure terms. |
| M1-44 | a5ae3c treated an arbitrary Logical parameter as unrestricted. The initial Copy check hid the Deed::create error and broke 15 charter inputs. | At typed export, after the contract, require Copy or a charter witness for that parameter. Reuse the charter language item for record layouts too. Test identity, duplication, unused values, aliases and an unrelated bound. | Conservative P0300 for bare by-value carriers only. Audit nested carriers and implicit Self separately. A stake witness does not make the deed copyable. |
| M1-45 | 88b3f0 exported a standalone logical value as an owned runtime result. | Stop with P0300 at the signature. Check both identity and forwarding. The pure logic equivalent still works. | A future general implementation must bind logical outputs at the call under core.syntax.functions. |
| M1-46 | Eight archived programs call assert or abort without the required root. | Mark four entries and four helpers for migration. Pass the root by value to an entry and a borrow to helpers. | Never silently grant authority or change the decided sources. |
| M1-47 | Six generic relation examples rely on uncalled laws. A loop exports an assignment without a guarantee. Mutable lending also hides a missing range fact. | Preserve the original gaps. Require explicit law applications, a loop guarantee and a separate range proof. | See the positive inventory for IDs. Classifications do not waive runtime checks. |
| M1-48 | The Lean grammar still accepted negative bounds. The resolution model assigned structural model impls to the projection's module. | Match the bound grammar. Read the library's marked relations from the same attribute reader as Lean types and use the modeled type for coherence. | Keep generated comparison disagreements visible until derives move to macros. |
| M1-49 | Fields of indexed permission records could lose their index binders when files were merged. | Bind indices before field types, substitute generic payloads at each use and retain the argument identities through export. Resolve the asset type through its language item. | Check reordered arguments and a wrong type. Typed export of Budget succeeds. Core still needs indexed record support. |
| M1-50 | Lifetime and Alive depended on library spellings. | Mark the declarations and use their resolved identities. Alive remains explicitly linear. | A library using leases::Key and leases::Lease checks and exports the indexed capability. No Discard waiver. |
| M1-51 | Rust and Lean bypassed impl prerequisites for two standard enums. | Use comparison language items and the ordinary nominal matching and requirement checks for Option and Result. Use the marked Model declaration when checking derives. | A renamed equality trait requires Allowed. A token with that bound succeeds and bool without it fails. The derive expander still needs replacement. |
| M1-52 | Named and tuple constructors checked most logical fields without their declared types. A valid numeric literal could be left untyped and a Boolean in a Nat field reached Core. | Instantiate every field type before checking the initializer, including shorthand. | source_parity::logical_fields_supply_expected_types_before_core covers shorthand and explicit fields through Core. type_decisions::logical_tuple_fields_check_literals_and_reject_wrong_types covers both body retention modes. |
| M1-53 | Lean discarded method bounds on encountering a trait with a where clause. Its comparison tests also assumed certain standard types compare without an implementation. | Instantiate trait prerequisites on their actual receivers. Use the marked declarations in the tests. Keep unsupported cases visible by reason. | type-numeric/optional-bound agrees at both widths. Reference.TypeDecisionsTests covers renamed and counterfeit traits and missing implementations. Generic call coverage still needs work. |
| M1-54 | Exporting a tuple containing proofs lost the propositions when translating its bare type. | Build the tuple type from the typed components and let the block keep its tail's type. Never assign the expected proposition to an unverified component. | typed::a_mixed_return_keeps_each_proof_on_its_own_component checks both orders. logic_functions.json now retains two actual proof types instead of fresh holes. Elaborating a mixed runtime and proof result is still open. |
| M1-55 | ac78a3 stopped on the proof returned with an updated deed. | Remove just this entry from differences.txt after checking the unmodified source. | chapter13_runs::a_returned_deed_needs_evidence_for_its_updated_stake checks exit 42 and empty stdout on both backends and profiles. Returning left_valid after update gives P0312. |
| M1-56 | Lean discarded valid generic call queries when an unrelated implementation was outside the reference subset. | Use an exact caller dictionary for a parameter with a zero-argument trait requirement. Still validate class constraints. | checkDeclaredEvidence covers the unrelated impl, wrong receiver and missing Copy. New disagreement on Deed::create remains visible. |
| M1-57 | Rust rebuilt unrelated implementation declarations even for exact caller evidence. | Forward dictionaries in requirement order only for simple type arguments and exact parameter bounds. Keep ordinary class checks and the full query for other calls. | forwarding_a_dictionary_preserves_receiver_and_class_requirements exercises both checking modes, including missing Copy, missing Discard and wrong receiver. |
| M1-58 | Runtime CI failed because exported kernels called assert without Abort and relied on unproved arithmetic. | Preserve the six workloads and domains. Reserve 4294967295 for invalid input or arithmetic failure in Proverb. Other languages still abort outside the domain. Check overflow flags or prove bounds. | run.py validates the first invalid input and maximum u32 for each Proverb kernel on both profiles, alongside all existing results and timed checksums. Review this benchmark ABI choice before comparing new timings to history. |
| M1-59 | The short-name filter counted bytes on candidates, so cât was proposed for câts even though cat was excluded for cats. | Count characters on both sides. Before edit distance, rule out ASCII candidates with too many characters absent from the spelling. | spelling_suggestions_count_characters_on_both_sides reproduces the old error. The independent table checks swaps, repeated characters, Unicode and budgets zero to four. |
| M1-60 | Logical comparison elaboration identified Eq and PartialEq by spelling even after the typer had switched. Two fixture libraries relied on spelling alone. | Use cmp.eq and cmp.partial_eq for logical bounds. Mark the two test library declarations explicitly. Do not alter the frozen inputs. | logical_comparison_bounds_use_the_marked_interfaces includes renamed traits and an unrelated Eq. Check both execution fixtures and the negative contract variants separately. |
| M1-61 | Reference types were found by scanning every declared type. Permission elaboration also matched module and declaration names. | Mark Ref, RefMut and Fungible with ref, ref_mut and fungible. Use the existing asset, deed and charter identities. Type snapshot changes are line offsets only. | Renamed shared and mutable references reach checked Core. Renamed Fungible works in both type checking modes. Associated permission contracts still stop with P0300 in elaboration. This does not address the separate spelling checks for lifetime operations. |
| M1-62 | Primitive operations silently ignored generic arguments, including xs.len<bool>(), x.to_bits<bool>() and f32<bool>::from_bits(n). | Reject arguments on the primitive qualifier or operation with P0201. Record the selected operation and operand once in the typed body. Advance the typed replay key. | Rust and Lean cover len, to_bits, from_bits and char::from, including both positions on associated calls. Replay moves all four operands and reuses all three bodies. Preserve the negative proof-slot test for user-defined len. |
| M1-63 | Solver symbol formatting consumed over a million calls on the mixed package. | Keep symbol text and IDs unchanged. Reserve space for one u32 suffix and concatenate known strings directly. | Local types instructions fell 3.67% at the same error count. Check the CI comparison against main. |
| M1-64 | Lean accepted logical equivalence without evidence on Flag and a generic parameter. A first attempt hid both disagreements by skipping their enclosing functions. | Use the existing implementation and prerequisite tables for relation calls. Keep exact equality intrinsic. Reject absent operator evidence with P0206. | The propositions fixture now compares all 36 entries in equivalence.prvb with no skips. Both widths retain 49,138 type comparisons. Controls cover tuple comparisons, wrong receiver and extra bounds. |
| M1-65 | Lean checked a nominal argument only when a body happened to demand it, missing Discard or reporting extra body results. | Check nested applications at the signature with the same prerequisites as calls. Skip the invalid body after a definite failure. Keep the decided examples unchanged, including the separate Opt bound conflict in M1-10. | Direct bodyless signature tests with absent and present evidence passed. Rust and Lean now agree on generic-requirements, linear-payload-not-dropped and constructor-facts at both widths. The omission counts did not change. |
| M1-66 | The reference treated both Deed::create calls as unknown. Removing the unused receiver indices from declarations also changed the declared arity. | Look up the deed language item in the existing method table. Omit unmentioned trailing receiver values only in the evidence query for a static method. Keep the full signature. | Hand-built referenced and unreferenced index tests, the standard library and create-is-not-a-term now agree at both widths. Both call results are compared without a skip. The nine extra comparisons in the first experiment also reflected changed method arities and are not a coverage gain attributable to this fix. The prohibition on permission steps in terms stands. |
| M1-67 | The Lean comparison sent the unexpanded parse alongside names and types indexed into expanded syntax. | Send the same selected syntax to both implementations, with no name answers for the resolver. Exercise both stages on an expanding declaration. | All 889 resolution cases and both type matrices have zero disagreements. This exposes four additional unsupported projection heads and three additional generic body omissions per width. Compared types fell from 49,147 to 49,039. Zero disagreements does not establish full coverage. |
| M1-68 | Comparison derives assembled source strings and selected a body by the trait declaration spelling, so a renamed equality trait could silently get an empty implementation. | 27597382 and 74df8299 use built-in token macros for the supported comparisons. Splice the bound path and subtrees, select by language item, and parse the token sequence directly. The byte buffer behind Node::text still stores spellings. This is not the general user-defined shape mechanism. | Test the renamed item through an import alias with a commented default and two bounds, plus atomic failure of an invalid template. Keep the four existing Chapter 13 checks for component contracts, inherited evidence, incorrect implementations and model comparisons. |
| M1-69 | Exposing macro output made missing equality evidence queries and structural coherence coverage visible. Treating all model projections alike caused false P0236 errors on structural relations. | Check explicit PartialEq calls like operator calls, subject to the same single-requirement guards. Identify the default structural model of a nominal type by declaration. Only exempt a structural comparison's outer projection from the form check. | Lean controls cover scalar and function receivers, unrelated projections and replacement models. Compare the generated impls, std Option and Result and the operators UI fixture at both widths. |
| M1-70 | Both structural-enum and structural-written-eq still have P0100 on Literal and Structural and a consequent P0206 in the generic helper. | These are recorded gaps in both resolution and Chapter 13. Defer RFC 0052 support to the static data slice. Do not teach equality about a spelling. | Keep both decided positives and both baseline entries. Agreement on the rejection is not evidence of feature support. |
| M1-71 | Quoting each token with an owned spelling left 11,300,141 instructions in splice alone on the local resolution workload. | ca61672c stores each token stream's spellings contiguously and adjusts token offsets when copying the range. No interpolated fragment is lexed. | The syntax test and all 12 resolver tests passed after this change. The instruction gate on 1851b088 predates the macro changes. Remeasure before deleting the old implementation. |
| M1-72 | The erasure test failed after three Unicode scalar examples added uses of the missing host function is. A count alone could hide substitutions. | 55973c60 checks all 58 exact fixture and binding pairs in all three policies. Raise the eligible minimum to 313 and the three unit floors to 454, 556 and 500. | The release corpus test passed. 55 missing pairs are from the earlier corpus. Its former count limit did not record their identities. |
| M1-73 | The driver test expected one JSON object for the Opt example. The lifetime snapshot also referred to the old source indices. | Check both P0225 diagnostics as a stream and isolate each with independent controls. Keep the decided example intact. Refresh only the two generated Alive names and the corresponding shared use. | The constructor driver test and recorded elaborations passed. The source with both the derive and aligned Discard bounds passes. A second manual control relaxing the declaration's bound also passes. |
| M1-74 | An explicit compute procedure could prove conjunctions but could not choose a disjunct. Constructing a decider certificate alone can claim a false answer. | Check closed candidates in the prelude at the procedure site, replacing the diagnostic replay specific to logical definitions. Defer unknown client constants to Core, but never use an unknown result to choose a side. Use the existing Or constructors and leave final checking to Core. No local fact search or automatic unfolding. | Exercise each side, two false alternatives, a nested conjunction with an open term, and a proposition available only as a local proof. |
| M1-75 | Inside a rewrite the expected goal changed while the written claim stayed unchanged. A proof block in an annotated let also received its goal too late. | Apply the scoped substitutions in order to written claims, shifting under binders. Give the initializer its annotation before elaboration. Keep the Eq.rec transport back to the outer goal. | Test chained rewrites and an unrelated false claim. A checked proof may escape its block. The equation used to obtain it may not. |
| M1-76 | The driver accepted a rewrite from n to itself justified by a false computation. The identical-side shortcut threw away the proof term. | Retain a checked logical let at the exact equation, with the continuation shifted under the binder. No new fact enters source scope. | Direct controls accept a proof of n = n and reject both a false calculation and a true proof of the unrelated 1 = 1. |
| M1-77 | Export lost the propositions of an arrow with a proof domain or result. A read of an arrow local also reconstructed the compact type. | Export both written types recursively and read the declared local type. Translate both sides in the same outer scope before shifting the range under Core's anonymous binder. | 10058023 accepts returning a function from proofs of p to proofs of q. Independently replacing either end with the other is rejected. |
| M1-78 | Proof equality lacked a translation, and reflexivity always used equality at universe 1. | Form equality at universe 0 with the actual proposition as its domain. Use the goal's universe for reflexivity. Leave conversion and proof irrelevance to Core. | Test distinct proofs of the same proposition, their use under a function, and the rejection of proofs of different propositions. All 49 source elaborator tests passed. |

## Loop exits

[The last entry in the loop decision](loop-exits.md) and
[chapter 40](../spec/40-proposed-loop-exits.md) require a loop to export
its facts through `gives` even when it has no `break`.
[The package rejection](../litmus-packages/loop-exits/exit-fact-dropped.reject.json)
checks that boundary. [Chapter 5](../spec/05-logic.md) and
[the single-file acceptance](../litmus/logic-facts/negated-condition-no-break.accept.prvb)
still allow the negated condition to escape implicitly.

Update chapter 5 and make the positive example export the exit fact.
Retain a rejection at the use of the missing fact. Check the reason and
location so an earlier failure cannot satisfy the rejection.

## Matching a generic enum

[The original issue](core-case-consume.md) left K2 open. The later
[owner decision](../CHANGELOG.md#moves-on-some-paths-only-owner-decisions)
and [chapter 3](../spec/03-values-and-places.md) require every arm to
consume the non-plain scrutinee if one arm moves it. The
[generic enum rejection](../litmus/core-case-consume/generic-enum-matched.reject.prvb)
still requires P0305 at that join. Both checkers accept the program.

Keep a positive case for the match. Add a negative control that tries
to use the consumed value afterwards. Verify that the program rejects
at that use and that unbound payloads are dropped exactly once. Retain
the distinct Core rule for a bare tag pattern and an empty binder list.

## Log

### 2026-12-13, PR #242

Found during comparison of the two source checkers. The migration
does not change either decided example. The later enum decision was
implemented in dcd36a2d69.

### 2026-12-14, PR #242

The [driver gate](../compiler/crates/driver/tests/chapter13_rejections.rs)
now pins both outcomes directly. A compiler-only control checks P0310
on the use after the match. The decided programs are unchanged. The
remaining work is to reconcile them in a design PR and check drop counts.

### 2026-12-14, PR #242, review ledger

Added M1-01 through M1-09. The loop row supersedes the earlier gate
description. The single-file loop example is now accepted by the general
source path. The later owner decision still needs reconciliation.

### 2026-12-14, PR #242, linked decisions

Indexed the remaining open decision issues from this PR as M1-10 through
M1-12. Replaced the empty Alive consumers in M1-01 with calls to required
trait methods. These tests no longer assume that losing an owned permission
is allowed.

### 2026-12-14, PR #242, erased member calls

M1-09 passed both wrong-asset controls and all six runtime cases. The
shared ABI originally tried to find the erased operation in a runtime
table. 36c06f3d uses the declaration to erase the call first. 40981e5c
reports the source of a cycle through a helper and an override as P0200.

### 2026-12-15, PR #242, owned permissions

M1-01 follows the recommendation to require consumption or transfer.
The new check targets the existing linear permission rule for both
runtime and erased exits. The earlier 75 passing tests predate the std
change. Verification of this change is pending.

### 2026-12-15, PR #242, empty match

M1-13 corrects an example introduced in this PR. The earlier JSON round
trip agreed with the checker's actual rejection but did not compare the
reason to the fixture author's intended rule. Run the Lean executable
alongside the Rust comparison.

### 2026-12-15, PR #242, workspace run

At 02c8ca05 the new Alive tests passed. The old compound case hit a
passing-mode error in a caller before checking the return. bd6b9519
retired it after separating coverage for shared inputs, moves, promised
outputs, pinned loans and unused ownership. The current changes still
need a clean run.
