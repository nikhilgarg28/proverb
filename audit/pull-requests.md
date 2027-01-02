# Proverb audit of 81 open pull requests

> **DO NOT MERGE.** This register accompanies the [compiler and language audit](README.md). It records the branches as they stood at the time of that audit.

- [Proofs, libraries and recent compiler work](#proofs-libraries-and-recent-compiler-work)
- [Overlapping language and runtime branches](#overlapping-language-and-runtime-branches)
- [Core, modules and metaprogramming](#core-modules-and-metaprogramming)
- [Earlier language and tooling proposals](#earlier-language-and-tooling-proposals)
- [Library clients, interop and development linking](#library-clients-interop-and-development-linking)

**59 of 81 open branches had at least one conflicting path** in a local Git merge simulation against [main at 5cf62d1d5](https://github.com/nikhilgarg28/proverb/commit/5cf62d1d5011905bcfc191e3926e213bebd91e8e). Start with the shared dictionary correction in the audit, then integrate #316 and the #310 → #311 → #312 stack with the same evidence identity rules.

This is a triage of the GitHub snapshot, including older and stacked branches. I compared changed paths from each PR’s own base. Only selected changes received detailed source review. No branches were merged or updated.

Each entry links to the PR and pinned head. The first count is the number of paths changed from the PR’s own merge base. The second counts conflicted paths from `git merge-tree --write-tree --name-only` against the reviewed main, including inherited work. A zero only means Git found no text or tree conflict. Numbers can change after restacking.

## Proofs, libraries and recent compiler work

### [#318](https://github.com/nikhilgarg28/proverb/pull/318) elaboration names the implementation evidence and Core only checks it

Adopt the separation. Carry a distinct evidence ID per instantiated obligation through erasure. Include projections, indices and supertrait paths.

[cc30a129f](https://github.com/nikhilgarg28/proverb/commit/cc30a129f7bbf5ba65a40a4349664d031ce8c2d0) · 17 changed · 0 conflicting

### [#317](https://github.com/nikhilgarg28/proverb/pull/317) logic-call parameters found from proof arguments

Keep inference local to the argument telescope. Make two possible solutions an ambiguity and fingerprint the selected evidence.

[9c6fa92c1](https://github.com/nikhilgarg28/proverb/commit/9c6fa92c1be9ed94e98726dea44f512382909a14) · 24 changed · 0 conflicting

### [#316](https://github.com/nikhilgarg28/proverb/pull/316) Build RFC 0084: kernel-checked equivalence laws and ExactEquiv

Prioritize the law proofs. Fix dictionary identity before integrating the new ordering pass. Run the dual-bound example in both orders.

[79e47d073](https://github.com/nikhilgarg28/proverb/commit/79e47d073264b056dfd372841157c34ff0fe8878) · 87 changed · 7 conflicting

### [#315](https://github.com/nikhilgarg28/proverb/pull/315) Re-record main's stale litmus records

Regenerate on the final stack and classify every regression. A clean merge alone says little about expected diagnostics.

[bddc39045](https://github.com/nikhilgarg28/proverb/commit/bddc39045e3fd734aee61031fdb9c5d3daf2ff25) · 7 changed · 0 conflicting

### [#314](https://github.com/nikhilgarg28/proverb/pull/314) Remove the committed compiler/target symlink

The reviewed main already lacks the target symlink. Preserve the hygiene check if it still adds coverage.

[ecfe23bd0](https://github.com/nikhilgarg28/proverb/commit/ecfe23bd0ad3176c21582b10d97d177b727e4138) · 2 changed · 0 conflicting

### [#313](https://github.com/nikhilgarg28/proverb/pull/313) a rewrite takes its proof after by

Syntax can wait. Lower both forms to the same typed equality transport and retain the reason for a failed rewrite.

[2be3afd79](https://github.com/nikhilgarg28/proverb/commit/2be3afd79c6b65cc6d20ca554f1fb63fde57ee08) · 22 changed · 0 conflicting

### [#312](https://github.com/nikhilgarg28/proverb/pull/312) Implement std::ops::Truncate for every integer pair

Separate the integer matrix from kernel conversion changes. Compare the latter against Lean and include opacity controls and 128-bit operands.

[49536a7fa](https://github.com/nikhilgarg28/proverb/commit/49536a7fad5fd91c7168f5c41b86eb996cde9f37) · 32 changed · 5 conflicting · based on `codex/case-search`

### [#311](https://github.com/nikhilgarg28/proverb/pull/311) Use known constructors in proof search and check dependent Core cases

Prefer this limited search policy. Check known-arm evidence, wrong tags and motives, including when the payload changes the result type.

[0a532d0c6](https://github.com/nikhilgarg28/proverb/commit/0a532d0c6a5b32fa487b86ed20863aa8fa6d29c5) · 52 changed · 3 conflicting · based on `codex/case-design`

### [#310](https://github.com/nikhilgarg28/proverb/pull/310) Require explicit case analysis and retain dependent Core cases

Prefer explicit branching on unknown values. Keep elimination expressive enough to write the missing cases by hand.

[9bd17b472](https://github.com/nikhilgarg28/proverb/commit/9bd17b472b16d0ef3997820d30f152e5efc1d297) · 11 changed · 0 conflicting

### [#309](https://github.com/nikhilgarg28/proverb/pull/309) the basics in foundation, and one value type for memory (Val)

Prototype a single memory value type with distinct logical and runtime projections. Require a checked round trip for non-Copy payloads.

[8af3ce64a](https://github.com/nikhilgarg28/proverb/commit/8af3ce64a83e2119471beb6d7119db9b6c309692) · 32 changed · 0 conflicting

### [#307](https://github.com/nikhilgarg28/proverb/pull/307) using blocks and Lend as a Scope, end to end

Split schema churn from implementation. Block generic Scope support until Inside indices survive substitution and a second scope cannot use the first key.

[f6bdd2907](https://github.com/nikhilgarg28/proverb/commit/f6bdd2907706994ee48a416670ec15ee320f2e55) · 883 changed · 12 conflicting

### [#294](https://github.com/nikhilgarg28/proverb/pull/294) Reconcile integer proofs and permission lookup with accepted RFCs (V0 F14)

Reconcile caller proofs with abort permissions. Pin zero shifted past width and a nonzero overflowing left shift at every layer.

[7d6ffc86d](https://github.com/nikhilgarg28/proverb/commit/7d6ffc86d6eb08573edd7a01f9bd508575393bd6) · 28 changed · 2 conflicting

### [#283](https://github.com/nikhilgarg28/proverb/pull/283) Spike: profile linear arithmetic and compare kernel-checked proofs

Take the direct-order proof experiment first. Measure term construction and independent recheck on real packages before changing arithmetic generally.

[ef1933c40](https://github.com/nikhilgarg28/proverb/commit/ef1933c40676b6078ace3460b160c75fb7c91038) · 12 changed · 0 conflicting

### [#280](https://github.com/nikhilgarg28/proverb/pull/280) Read indexed packed IR directly in Cranelift for Jitter

Defer the format migration. The branch reports faster walks but no resolved test latency win. Measure a genuinely large invalidation.

[b0988bed3](https://github.com/nikhilgarg28/proverb/commit/b0988bed3bd32a2b11edd863c58458464c900ea1) · 15 changed · 4 conflicting

### [#260](https://github.com/nikhilgarg28/proverb/pull/260) Spike: storage protocols as Corps over a processor-only machine model

Keep as a reference model. Make explicit which observations the processor semantics can justify for typed moves.

[4a05d9f70](https://github.com/nikhilgarg28/proverb/commit/4a05d9f7057dda006bd84c9bc88592b7e8810481) · 47 changed · 0 conflicting

### [#258](https://github.com/nikhilgarg28/proverb/pull/258) Explore Corp ownership, Heap, Partial and memory semantics in five Lean spikes

Retain the competing storage examples as theorem tests. Reconcile with current Machine before importing interfaces.

[590472893](https://github.com/nikhilgarg28/proverb/commit/590472893055ac18e959e1a10331a9345b38c50b) · 62 changed · 0 conflicting

## Overlapping language and runtime branches

### [#254](https://github.com/nikhilgarg28/proverb/pull/254) Require PartialEquiv for logical equality and check PartialEq model bounds

Compare only remaining gaps with current model bounds and #316. Preserve tests for short circuiting.

[0feb20b80](https://github.com/nikhilgarg28/proverb/commit/0feb20b805537d7585f3d8ba7b48eaa68eaf9662) · 55 changed · 39 conflicting

### [#253](https://github.com/nikhilgarg28/proverb/pull/253) Require ExactEquiv to infer sameness from logical equality

Fold the distinction between equivalence and substitution into RFC 0084. Avoid two exactness mechanisms.

[fc0d98c60](https://github.com/nikhilgarg28/proverb/commit/fc0d98c6034b7cb91c1b5072a3497631a7df0177) · 5 changed · 1 conflicting

### [#252](https://github.com/nikhilgarg28/proverb/pull/252) Build: try blocks and ? (RFC 0002)

Port by behavior. Test failure propagation through a live borrow, pending drop and scope exit on both return edges.

[65c1226a6](https://github.com/nikhilgarg28/proverb/commit/65c1226a6f0b45dc588c23e87ca0d741d79a9688) · 98 changed · 853 conflicting · based on `claude/scope-types`

### [#251](https://github.com/nikhilgarg28/proverb/pull/251) Operators on generic values call their operator trait's member

Preserve generic operators as ordinary trait calls. Test two right operand types through the same forwarding function.

[c22153da7](https://github.com/nikhilgarg28/proverb/commit/c22153da76a23e65eb47d9f8ce54dcf419afea72) · 11 changed · 9 conflicting

### [#248](https://github.com/nikhilgarg28/proverb/pull/248) a char's snapshot carries its bound

Couple the scalar bound to the exclusion of surrogates. Verify agreement with the current char representation.

[2b73acc5a](https://github.com/nikhilgarg28/proverb/commit/2b73acc5acdd2529ba9175ccc4d7d75136342076) · 6 changed · 5 conflicting

### [#247](https://github.com/nikhilgarg28/proverb/pull/247) Core admits char to integer conversions

Compare with current cast tests. Keep lossless conversion and the resulting logical value fact together.

[b24497c6c](https://github.com/nikhilgarg28/proverb/commit/b24497c6c8788e23e716f17465f9000fdcbf147b) · 20 changed · 3 conflicting

### [#246](https://github.com/nikhilgarg28/proverb/pull/246) Search reads a known match fact first when it states the goal

Retain exact known-fact reuse in #311. Check that an unrelated branch fact cannot escape its branch.

[9b0ed2c39](https://github.com/nikhilgarg28/proverb/commit/9b0ed2c399866f1451c5fd544b8663f324393971) · 1 changed · 8 conflicting · based on `claude/search-cases-agent3`

### [#245](https://github.com/nikhilgarg28/proverb/pull/245) Logical results from function bodies

Keep logical outputs in a dependent telescope. Demonstrate a returned index that appears in the runtime result.

[b44961afd](https://github.com/nikhilgarg28/proverb/commit/b44961afdcd6c0cfccc594609716c64fad00ecbc) · 14 changed · 0 conflicting

### [#243](https://github.com/nikhilgarg28/proverb/pull/243) Lean reference: unsigned shift counts and reserved size names

Compare against current Lean shift tests. Include negative signed operands and unsigned counts wider than the shifted type.

[1aae1704d](https://github.com/nikhilgarg28/proverb/commit/1aae1704ddf0ad2faa22479513eee4f45fdea34f) · 1 changed · 1 conflicting

### [#241](https://github.com/nikhilgarg28/proverb/pull/241) Explore demand-driven native execution and isolated tests with Jitter

Jitter already ships on main. Port any missing isolation and cache measurements independently.

[1a0c9d381](https://github.com/nikhilgarg28/proverb/commit/1a0c9d38178a3fe71cb5aab791dcdcb4d7534d6a) · 138 changed · 7 conflicting

### [#240](https://github.com/nikhilgarg28/proverb/pull/240) std: `Truncate<S>` for every integer pair (litmus type-numeric/truncate)

Prefer #312 as the working branch. Compare the old signed-to-unsigned matrix for missing boundary cases.

[463b947ab](https://github.com/nikhilgarg28/proverb/commit/463b947abbcf73a3437017d6c567679554bfa1a6) · 48 changed · 24 conflicting

### [#238](https://github.com/nikhilgarg28/proverb/pull/238) Search splits on a run-time enum value with dependent cases

Keep dependent elimination tests. Automatic splitting on unknown values conflicts with the policy in #310.

[fdc223d4b](https://github.com/nikhilgarg28/proverb/commit/fdc223d4bc8956681af8b9892b02fd04dfe3a986) · 13 changed · 19 conflicting · based on `claude/dep-cases-agent3`

### [#237](https://github.com/nikhilgarg28/proverb/pull/237) Core cases takes a motive (RFC 0076 P2)

Preserve motive checking in #311, including substitution under nested binders.

[f311782cb](https://github.com/nikhilgarg28/proverb/commit/f311782cb9f7d5c52af74e7ebc96cb1d5f135609) · 38 changed · 15 conflicting · based on `claude/rfc-0076-agent3`

### [#235](https://github.com/nikhilgarg28/proverb/pull/235) Search splits on a matched value and impl contracts under the impl's bounds and linear reads defined results

Separate impl-scope contract tests and arithmetic result facts from the old automatic splitting policy.

[03865a996](https://github.com/nikhilgarg28/proverb/commit/03865a996324f44a7abdf7ed101a12f74a566cd4) · 15 changed · 8 conflicting · based on `claude/rfc-0076-agent3`

### [#234](https://github.com/nikhilgarg28/proverb/pull/234) proof by cases on a value

Resolve against #310 before applying. Put the branching policy in search, independent of Core expressiveness.

[5e9d7db7f](https://github.com/nikhilgarg28/proverb/commit/5e9d7db7fa70db52410e5eb1f405ff70c2ccf90c) · 8 changed · 0 conflicting

### [#233](https://github.com/nikhilgarg28/proverb/pull/233) Build checked `Slot<T>`, derive Partible companions and measure their release code

Port Slot separately from derives and backend changes. Exercise partial initialization and a destructor with a visible count.

[081e46e28](https://github.com/nikhilgarg28/proverb/commit/081e46e282e22e548e0bba302708c8f95f6a8261) · 582 changed · 133 conflicting

### [#232](https://github.com/nikhilgarg28/proverb/pull/232) implementations for the structural model of a type

Confirm that user models and structural models have a single coherent implementation choice after normalization.

[db55bfea3](https://github.com/nikhilgarg28/proverb/commit/db55bfea381e505b2f1effa22de83dba736ec0cf) · 10 changed · 0 conflicting

### [#230](https://github.com/nikhilgarg28/proverb/pull/230) Specify Slot, `Partial<T>`, Partible and checked storage conversions

Use Slot as the smallest storage milestone. Specify ownership of every still-live field and completion after an early exit.

[d03920589](https://github.com/nikhilgarg28/proverb/commit/d03920589decc5a915e2a61128980aa760dec166) · 26 changed · 0 conflicting

### [#229](https://github.com/nikhilgarg28/proverb/pull/229) Conversion primitives named by destination; wrapping conversion values (RFC 0075 build)

Reconcile with the conversion identities in #312. Check both operand and destination after target width substitution.

[ecf6c07e7](https://github.com/nikhilgarg28/proverb/commit/ecf6c07e75ee9232f66ab3e2285b1394f970d7fa) · 21 changed · 3 conflicting

### [#228](https://github.com/nikhilgarg28/proverb/pull/228) what a using block knows, and RFC 0030 in the chapters

Pair with #307. Say which facts survive exit and how the final referent model becomes available.

[84e96a63a](https://github.com/nikhilgarg28/proverb/commit/84e96a63a74d1b8b0f3c2ba90df59e361b306b00) · 37 changed · 0 conflicting

### [#227](https://github.com/nikhilgarg28/proverb/pull/227) wrapping conversion values and logical values as Copy

Split numeric conversions from the Copy policy for logical values. Keep linear holdings distinct from freely copied models.

[0c3fef72d](https://github.com/nikhilgarg28/proverb/commit/0c3fef72d211ab378657252a5ec7508d773c4dbe) · 5 changed · 0 conflicting

### [#226](https://github.com/nikhilgarg28/proverb/pull/226) Expand the runtime suite and tune LLVM and Cranelift code generation

Port the extra workloads first. Gate first-write elimination separately with early-exit, alias and old-value tests.

[b5b0fe7e3](https://github.com/nikhilgarg28/proverb/commit/b5b0fe7e3dd8950d9e12dfce788bbab303848431) · 113 changed · 14 conflicting

## Core, modules and metaprogramming

### [#208](https://github.com/nikhilgarg28/proverb/pull/208) declared propositions in the core

Require a checked introduction and elimination story for declared propositions before adding another Core form.

[519513573](https://github.com/nikhilgarg28/proverb/commit/519513573916ace540431a007a2a2b450c42c7a4) · 30 changed · 1896 conflicting · based on `claude/project-thread-ql41c5`

### [#207](https://github.com/nikhilgarg28/proverb/pull/207) Macros step 4: declaring macros (derive)

Keep derives as generated declarations checked like handwritten code. Include generated inputs in invalidation.

[49e373121](https://github.com/nikhilgarg28/proverb/commit/49e373121f2e33064af9b8302b80a4d8b38abcb1) · 83 changed · 1762 conflicting · based on `claude/macros-build`

### [#206](https://github.com/nikhilgarg28/proverb/pull/206) Trait value gaps: indexed and Copy binders, more patterns

Test indexed witnesses across existential open and repack, including Copy bounds and repeated interfaces.

[21041a360](https://github.com/nikhilgarg28/proverb/commit/21041a360574f3f2dc596529c28f83c4f5ddebca) · 118 changed · 1736 conflicting · based on `claude/rfc-0069-any-binder-forms`

### [#204](https://github.com/nikhilgarg28/proverb/pull/204) Build the Proverb website from repository content on every main push

Review independently as publishing infrastructure. Derive feature status from measured support with a pinned compiler.

[acf73eada](https://github.com/nikhilgarg28/proverb/commit/acf73eada74b3f5926210ebf995ade6a43976ecb) · 35 changed · 11 conflicting

### [#198](https://github.com/nikhilgarg28/proverb/pull/198) Package cases await their build in litmus-packages/pending.txt

Keep a tracked pending list only if CI also fails when a pending case unexpectedly passes or changes failure.

[762c51d6e](https://github.com/nikhilgarg28/proverb/commit/762c51d6e6d197d608c5c0ec5a5d2a1e28f4551a) · 9 changed · 3 conflicting

### [#196](https://github.com/nikhilgarg28/proverb/pull/196) Some types (accepted)

Test existential packaging and reopening through a second package and an erased generic function.

[48b23e432](https://github.com/nikhilgarg28/proverb/commit/48b23e4328d33819e22aa8aee3fb0bc43801f9a8) · 48 changed · 1603 conflicting · based on `claude/rfc-0059-any-module`

### [#191](https://github.com/nikhilgarg28/proverb/pull/191) which logic bodies proof search sees, open logic fn, opaque props

Important for edit speed. Keep search visibility separate from conversion transparency and record exactly which bodies clients use.

[ac1669423](https://github.com/nikhilgarg28/proverb/commit/ac166942382cb99fd85757e46750bc897a54285e) · 51 changed · 1687 conflicting · based on `claude/project-thread-q5jiel`

### [#189](https://github.com/nikhilgarg28/proverb/pull/189) calls through function pointers at generic types

Test a generic callback in shared and specialized code. Check representation, hidden arguments and invocation effects.

[9ba9811af](https://github.com/nikhilgarg28/proverb/commit/9ba9811af9993be85067eefd0cf43bf5d86650f2) · 16 changed · 102 conflicting · based on `claude/rfc-0022-core-trait-values`

### [#188](https://github.com/nikhilgarg28/proverb/pull/188) the memory vocabulary of std::mem

Reconcile the vocabulary with #309 and RFC 0082. Avoid maintaining two competing public memory APIs.

[c94ab8aca](https://github.com/nikhilgarg28/proverb/commit/c94ab8acacec1c053a581c3fd9f9bbd07e2befcb) · 2 changed · 1682 conflicting · based on `claude/project-thread-etwo4j`

### [#181](https://github.com/nikhilgarg28/proverb/pull/181) const parameters and constant evaluation

Start with typed array lengths and target-aware evaluation. Defer general evaluation until termination and cost are specified.

[95438fefb](https://github.com/nikhilgarg28/proverb/commit/95438fefbc59ffc09b31f8082b43422ffe4e56fe) · 119 changed · 2 conflicting

### [#177](https://github.com/nikhilgarg28/proverb/pull/177) Add the fiber design study for review

Keep as a study until the sequential ownership and cleanup contracts are executable.

[9b4cd414e](https://github.com/nikhilgarg28/proverb/commit/9b4cd414e326568ba08af8a9a94dfcadfcb1de9e) · 2 changed · 0 conflicting

### [#172](https://github.com/nikhilgarg28/proverb/pull/172) Trait values in the core: Lean model and the compiler's checker (RFC 0022)

Use current Core trait-value tests as the baseline. Port only missing model and checker cases.

[4d8c7590e](https://github.com/nikhilgarg28/proverb/commit/4d8c7590e16aecbd7c59e2ec7484a9da47b0db55) · 28 changed · 1732 conflicting · based on `claude/project-thread-q5jiel`

### [#167](https://github.com/nikhilgarg28/proverb/pull/167) macros

Defer broad macros. Bound expansion work and keep source origin and dependency information for every generated item.

[b574b4979](https://github.com/nikhilgarg28/proverb/commit/b574b497931780c343f7345f14dfb5bc84256772) · 200 changed · 10 conflicting · based on `claude/project-thread-0ploh3`

### [#164](https://github.com/nikhilgarg28/proverb/pull/164) module specs, spec mod and impl mod

Compare to current module specs. A private edit should not recheck a client unless a visible definition or evidence choice changes.

[f26401341](https://github.com/nikhilgarg28/proverb/commit/f26401341bd3187c66b8f9e19213d6b5f9b17d60) · 89 changed · 86 conflicting

### [#162](https://github.com/nikhilgarg28/proverb/pull/162) borrowed permissions in two modes, and drop with a contract

Test the permission state before and after a conditional drop. Require exactly one use of a non-discardable resource.

[be8d68d3f](https://github.com/nikhilgarg28/proverb/commit/be8d68d3f6660df240751ffd813f4f36bc7cb65a) · 40 changed · 1 conflicting

### [#145](https://github.com/nikhilgarg28/proverb/pull/145) operator traits

Reconcile against existing std operators and #251. Generic and primitive syntax should agree on overflow obligations.

[a2bbed926](https://github.com/nikhilgarg28/proverb/commit/a2bbed9263a50f244a4cbb703697a4aa38bc11a0) · 93 changed · 54 conflicting

## Earlier language and tooling proposals

### [#138](https://github.com/nikhilgarg28/proverb/pull/138) clear a plain place before an overwrite

Keep the distinction between clearing an ordinary place and consuming its prior linear contents. Test self-assignment.

[80bc9d964](https://github.com/nikhilgarg28/proverb/commit/80bc9d9644ad0a54aa30e4356a464cbcbef7c23a) · 10 changed · 612 conflicting · based on `claude/project-thread-q5jiel`

### [#132](https://github.com/nikhilgarg28/proverb/pull/132) Erasure of chapter 13 Core, shared diagnostics, message and thread-count checks

Compare to the current eraser. Preserve diagnostic and thread-count checks on the live pipeline.

[492e44deb](https://github.com/nikhilgarg28/proverb/commit/492e44deba3442aaf97de55bcc0c9c3e034dcaeb) · 26 changed · 3 conflicting

### [#131](https://github.com/nikhilgarg28/proverb/pull/131) defaults for generic parameters

Apply defaults once before canonicalization. A changed default should invalidate omitted uses only.

[b1e898632](https://github.com/nikhilgarg28/proverb/commit/b1e898632dfec6cd2a6fad77d7c8c4c052e8c469) · 28 changed · 2 conflicting

### [#130](https://github.com/nikhilgarg28/proverb/pull/130) single-file packages

Main already supports single-file packages. Retain lockfile and manifest selection tests.

[5d4f794c1](https://github.com/nikhilgarg28/proverb/commit/5d4f794c10f3390cb230902afd258b62e29b9398) · 22 changed · 2 conflicting

### [#128](https://github.com/nikhilgarg28/proverb/pull/128) closures as generics, and tuples of places in the core

Prioritize consuming closures for iterator adapters. Distinguish repeated mutable captures from a one-shot move.

[fea2a81de](https://github.com/nikhilgarg28/proverb/commit/fea2a81de07eea401fa08df312fd8f6c3a015de8) · 19 changed · 523 conflicting · based on `claude/rfc-0023-erased-fns`

### [#127](https://github.com/nikhilgarg28/proverb/pull/127) erased functions in place of permission steps

Erased functions already exist. Retain termination, dependency-cycle and runtime-effect rejection cases.

[cc245899a](https://github.com/nikhilgarg28/proverb/commit/cc245899a38e5fb73f90a06bf5318cf568b7ce5d) · 34 changed · 524 conflicting · based on `claude/charter-deed-build`

### [#124](https://github.com/nikhilgarg28/proverb/pull/124) split-stack task records

Defer stack records until task suspension has specified ownership of live loans and values.

[5add35c9e](https://github.com/nikhilgarg28/proverb/commit/5add35c9e70d34d9d24d5af39521885844f2094a) · 9 changed · 2 conflicting

### [#123](https://github.com/nikhilgarg28/proverb/pull/123) pr-check: let a design pull request re-record the litmus records

Keep snapshot maintenance separate from semantic decisions. Require reasoned review of every changed outcome.

[68319ed45](https://github.com/nikhilgarg28/proverb/commit/68319ed4560d3c3494fad590e9a1912c2de275ac) · 2 changed · 1 conflicting

### [#122](https://github.com/nikhilgarg28/proverb/pull/122) Ptr::dangling, a pointer for containers that have not allocated

Require the empty container representation to distinguish an unallocated aligned pointer from storage authority, including zero-size elements.

[ede1651d9](https://github.com/nikhilgarg28/proverb/commit/ede1651d98299af403b4530458b52aef65c32a8a) · 10 changed · 2 conflicting

### [#117](https://github.com/nikhilgarg28/proverb/pull/117) sequences in std, named logical constants, and Vec

Use the Vec contracts as a client test. Start with a fixed-capacity buffer to isolate model and initialization problems.

[b549f449e](https://github.com/nikhilgarg28/proverb/commit/b549f449ee3073a79c09167e779a3490cf3c0418) · 21 changed · 2 conflicting

### [#115](https://github.com/nikhilgarg28/proverb/pull/115) root permissions for the host

Compare with actual host entry and grants. Exercise missing roots and ensure library callers receive no ambient capability.

[0d754a0ab](https://github.com/nikhilgarg28/proverb/commit/0d754a0ab900e972d5295e335bc8c5fce4d837a4) · 16 changed · 5 conflicting · based on `claude/rfc-0003-f23`

### [#113](https://github.com/nikhilgarg28/proverb/pull/113) std language items via attr(Lang)

Prefer stable language item identities. Audit remaining string comparisons in elaboration against this design.

[5f8f7a950](https://github.com/nikhilgarg28/proverb/commit/5f8f7a950363e55264b92ff87c0b75d52f310cf5) · 14 changed · 2 conflicting

## Library clients, interop and development linking

### [#112](https://github.com/nikhilgarg28/proverb/pull/112) std: Option, Result, mem::replace and swap on current main

Current std includes these APIs. Use the old branch as a source of cross-profile client tests.

[bd1230150](https://github.com/nikhilgarg28/proverb/commit/bd123015074afd57bd1b5736198e6a91c8ac5047) · 15 changed · 11 conflicting

### [#111](https://github.com/nikhilgarg28/proverb/pull/111) lean: model the split-stack record layout checker and prove it sound

A layout theorem is useful evidence for one checker. Require the emitted record and runtime consumer to agree before extending the claim.

[33379894c](https://github.com/nikhilgarg28/proverb/commit/33379894cf01e045e18972acc73af896694df64a) · 6 changed · 3 conflicting

### [#110](https://github.com/nikhilgarg28/proverb/pull/110) Preserve returned lifetime indices in runtime backing

Reproduce the returned-key case in a client package. Use it as a regression for #307 and #245.

[0b750be17](https://github.com/nikhilgarg28/proverb/commit/0b750be17cf5db8b67c3eca3e97aedcdab02da04) · 4 changed · 3 conflicting

### [#108](https://github.com/nikhilgarg28/proverb/pull/108) design/async: split stacks for dense fibers (C11–C16)

Defer scheduling mechanics. Define what a suspended frame owns and what remains valid on resume.

[554b11a89](https://github.com/nikhilgarg28/proverb/commit/554b11a890e9fe4e30ebfbbc9595cdc34128f7de) · 3 changed · 0 conflicting

### [#105](https://github.com/nikhilgarg28/proverb/pull/105) Rust crates from Proverb, with spike and Lean model

Defer broad Rust interop. First demonstrate one ABI-stable resource wrapper with audited foreign assumptions.

[70a5698ae](https://github.com/nikhilgarg28/proverb/commit/70a5698aeecdcb33a12fb5d70e5acb1fce81b6e0) · 49 changed · 0 conflicting

### [#102](https://github.com/nikhilgarg28/proverb/pull/102) Design generic using with call-scoped permissions

Reconcile generic scopes with #228 and #307. Test early return, nesting and restoration on each edge.

[6715c9458](https://github.com/nikhilgarg28/proverb/commit/6715c9458366d034568de7aad2693366ebb078b1) · 38 changed · 1 conflicting

### [#101](https://github.com/nikhilgarg28/proverb/pull/101) issues: target-width slice extents also unblock Rust interop

Keep target-width extents in the memory and ABI test matrix. Use a 32-bit target check beside 64-bit execution.

[fff4c6d1a](https://github.com/nikhilgarg28/proverb/commit/fff4c6d1aabf55f8967bc652a0fe7cdc57cc92c1) · 1 changed · 0 conflicting

### [#99](https://github.com/nikhilgarg28/proverb/pull/99) Qualify the Apple Silicon development linker

Keep platform qualification separate. Require native measurements and agreement with a full relink on the target.

[ac45acd41](https://github.com/nikhilgarg28/proverb/commit/ac45acd419cdde75686fe08cbfc3b14713bbfa00) · 114 changed · 35 conflicting

### [#98](https://github.com/nikhilgarg28/proverb/pull/98) Continue checked foundations for standard-library clients

Extract smaller clients for the current std and compare their results with existing coverage before porting code.

[f041d7f68](https://github.com/nikhilgarg28/proverb/commit/f041d7f68795b0b10f44b2e106f88b0d9912991c) · 254 changed · 65 conflicting

### [#92](https://github.com/nikhilgarg28/proverb/pull/92) development edit-loop compile time

Retain the measurement goals. Add session latency distributions, validation cost and peak memory after long runs.

[5fc823628](https://github.com/nikhilgarg28/proverb/commit/5fc82362825a9049503d035f1ff9394d784a47ed) · 7 changed · 0 conflicting

### [#91](https://github.com/nikhilgarg28/proverb/pull/91) Build the Proverb linker kernel and an opt-in incremental ELF linker

Require measured link time on a real edit workload. Compare each incremental executable with a clean relink.

[f0004b9f3](https://github.com/nikhilgarg28/proverb/commit/f0004b9f3394e099e7c551622e37e1e3a73441d8) · 109 changed · 35 conflicting

### [#90](https://github.com/nikhilgarg28/proverb/pull/90) Verified incremental development linking

Scope any linker guarantee to its inputs, relocation semantics and output. Prioritize the measured test loop.

[95b348507](https://github.com/nikhilgarg28/proverb/commit/95b34850798b1768cd8066ad0ee60ced328802be) · 2 changed · 0 conflicting

### [#86](https://github.com/nikhilgarg28/proverb/pull/86) Transfer owned Alive permissions through source contracts

Test a single transfer and rejected duplicate transfer of Alive across a package boundary under current permission rules.

[4d82514e1](https://github.com/nikhilgarg28/proverb/commit/4d82514e16a24ba666269b7479b8d56075955132) · 27 changed · 17 conflicting

### [#79](https://github.com/nikhilgarg28/proverb/pull/79) Check and elaborate generic library APIs across packages

Exercise actual generic clients after private-body and public-bound edits. Compare clean and incremental diagnostics.

[b0e3c0f26](https://github.com/nikhilgarg28/proverb/commit/b0e3c0f26f56e3a3a50c87c3ee8137ca7309b09d) · 34 changed · 13 conflicting

### [#39](https://github.com/nikhilgarg28/proverb/pull/39) Study threading, shared ownership, and scope confinement

Keep concurrency as research until ownership transfer and a memory model for interference are specified.

[59d9be373](https://github.com/nikhilgarg28/proverb/commit/59d9be37306217a3558b47c2f7eef23462a65d65) · 30 changed · 1 conflicting
