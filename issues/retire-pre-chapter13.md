# Retire the pre-Chapter 13 compiler

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #273, [M1 acceptance evidence](pipeline-exit.md#log) at 9d2a98758
- **Blocks:** a single source compiler for check, build, run and test
- **Rules:** `core.syntax.decls`, `elab.hole`, `fn.entry.roots`, `trust.import.roots`, `logic.facts.loop-exit`

## Goal

Have one source elaborator, one Core admission and checking path and one
erasure implementation. Keep the command line, model comparisons and
regression suite usable as each old consumer is removed. New execution
policies, storage engines and scheduling experiments are out of scope.

## Original retirement checklist

The [post-removal audit](#2026-12-18-pr-273-audit-after-c0036c21c)
maps the owner decisions to their replacement tests. The original boxes
below record the earlier plan, including features superseded by RFC 0080.
The [pipeline gates](pipeline-exit.md) define completion for supported
rules. A demonstrated loss on a supported program reopens M1.

- [ ] Apply the [twelve owner decisions](m1-owner-decisions.md) and test
  both sides of each changed boundary. Record any use of the loop fallback.
- [x] Require C header validation during source checking, independently
  of resolving runtime bindings at build time. The [runtime tests](../compiler/crates/driver/tests/chapter13_runs.rs)
  cover missing and incompatible headers, target disagreement, a declared
  function missing at link time and a linked call with a known exit.

- [x] Give the runtime suite independent expected exits. Keep separate
  coverage for programs outside the executable entry ABI.
- [x] Run production and test declarations through Chapter 13 before
  selecting tests. Check report bridges as ordinary callers before
  publishing their external names.
- [x] Check the entire standard library, including its definitions, and
  keep libraries for different widths and byte orders distinct.
- [x] Track source verdicts and diagnostic locations independently of the
  old compiler. The [positive gap list](../compiler/crates/driver/tests/chapter13_positive_gaps.txt)
  records current failures. Preserve the coverage demonstrated by the old
  compiler. Leave features unsupported by both for later vertical slices.
- [ ] Complete source parity for lending and the trust report, Charter
  steps, records with dependent permission fields and float bit conversion.
  Exercise both accepted and rejected programs, including ordinary calls
  to functions that need permissions.
- [x] Allow source checking of imported signatures. Check the caller's
  permissions before requiring a runtime binding for code generation.
- [ ] Test cache behavior by stage. Reuse of typed bodies alone does not
  establish reuse of lowering or proof checking. Check changes to headers,
  unfolded bodies, shifted source locations, configuration, dependencies
  and incomplete modules. Compare with a fresh check and executable.
- [x] Switch all source commands together. Remove the legacy whole-program
  cache reader and writer, the source selector and its test flags. No
  fallback on failure.
- [ ] Migrate developer commands and direct Core inputs. Preserve
  rejection tests that bypass the source compiler, including invalid
  entries, proofs and permission flows.
- [ ] Remove obsolete implementations, fixtures generated solely for the
  former model after their coverage has moved, and their build dependencies.
  Keep decided inputs intact. Resolve [conflicting precedents](chapter13-migration-expectations.md)
  and [model derivation](partial-equiv-constructor-facts.md) separately.

## Replacement baseline

At 81091682, compare each filename in the single-file positive gap list
with the old `compiler/crates/{resolve,types,elab}/tests/litmus.txt`
snapshots at that revision. Of 84 programs, 20 failed resolution, five
failed type checking, 58 had declarations left out by elaboration and
one had an elaboration error. None reached a recorded Core acceptance.
Keep running these programs and recording changes. A new failure in a
previously passing program still blocks retirement.

The old elaborator recorded 80 complete positive acceptances. The 69
single-file cases belong in the CLI sweep. The other 11 use multiple
files and require a package-aware check. These snapshots cover only
litmus inputs. Check compiler-specific cases, execution, diagnostics and
direct Core rejections separately before retiring their old consumers.

## Verification

Run the release driver tests with Jitter enabled, including
`build_commands`, `chapter13_rejections` and `chapter13_runs`. Check loose
files, packages, explicit standard-library overrides and all four target
layouts. Repeat the workspace tests and the Lean check, erasure and run
comparisons. Verify the final source tree has no selectable old compiler
or hidden references to its outputs. A successful comparison of programs
accepted by both compilers cannot detect a newly rejected source program.

## Log

### 2026-12-14, PR #242

The initial source-default experiment at 2faa275cf passed 94 of 132
driver command tests. A later build with C publication and the complete
standard library passed 112 of 137. An external test harness selecting
Chapter 13 for source commands at 0ffdc1927 passed 124 of 137. The
remaining failures comprised seven cache tests, two lending tests, two
Charter and record tests, one float conversion and one imported-signature
regression. These are measurements of specific revisions. The default
was unchanged in those commits.

### 2026-12-14, source contracts and replay

The seven focused entry, import, trust and publication tests passed.
The driver checks permission obligations at a call even when a trusted
foreign declaration has no runtime binding. Producing an artifact still
requires that binding. The source acceptance and rejection suite passed
all three gates with runtime permission steps. The Charter worker returned
42 in both Cranelift profiles. Crossing two assets was rejected by Core,
but originally misreported as a compiler bug.

The cache regressions now exercise real typed archives across processes,
including corruption, and live proof checking with serial comparisons.
The native object test exposed missing file origins. After restoring
them, changing one module retained two objects and rebuilt one. Persistent
reuse of the old compiler's proof receipts is not available in Chapter 13.

### 2026-12-14, one command pipeline

The final external source-selection probe before switching the default
passed 133 of 137 tests. Remaining cases involved lending, a dependent
record and float conversion. bb217b99 switched check, build and run to the
same source path as test. cdbfffff removed the selector. The driver no
longer stores or reads the former whole-program representation.

The Rust checker, printer and JSON round trip agree with the 809 Lean
fixtures through 80e2aaec. Coverage now includes paired scope entry and
exit, foreign function definitions and records containing logical fields.
The model compares rejection rules as well as acceptance. This caught a
mislabeled foreign error in the Rust JSON encoding. The binary library
encoding also needs a fixed field count, even where JSON omits defaults.

The five codegen entry tests now exercise Chapter 13. 57e7691f replaces
the remaining developer CLI path. Six direct Core tests passed in a
release probe, including rejection of missing evidence, a stale library
stamp, mismatched target widths, and an unbound trusted declaration.
The overflow case exposed an unnecessary join after tuple destructuring.
ca270543 keeps the continuation in scope when the pattern needs no test.

Remaining removal work includes the source regression harnesses, old
model exports, xtask comparisons and benchmarks, and the source generic
query engine's dependency on the former Core types. Keep the Chapter 13
instance termination check when separating that engine. The old model
and compiler-only tests still serve as references during this work.

### 2026-12-14, comparing source acceptance before deleting the old tests

The previous compiler's source tests exercise cases absent from the decided
litmus programs. Comparing the same inputs against Chapter 13 exposed
several places where compilation succeeded after losing an obligation.

- An exclusive reborrow makes its parent unreadable in proofs as well
  as in executable code. The Lean and Rust checks now agree on all 812
  exported programs, including two allowed reads and a rejected parent
  read. Printing and JSON round trips also passed.
- A nested explicit proof now retains both propositions. Supplying evidence
  for another proposition gives P0200. The test initially expected the
  missing-proof diagnostic P0312. The corrected harness passed along with
  the logical-read and cross-crate dependent record regressions.
- Selecting a trait witness no longer authorizes reduction. The two
  focused elaborator tests cover failure without an opening and successful
  use of the equation in an authorized implementation.
- Final reads belong in postconditions. The type checker also checks
  explicit model operands and rejects arguments supplied to a primitive
  or type parameter. The full 32-test types target passed before the final
  read change. Four targeted checks passed afterward, including the
  standard library and recorded source verdicts.

The lending, trust report, overflow and cross-crate permission record
probes passed on the release build. The single-file acceptance comparison
matched the remaining 85 recorded gaps after restoring two positives.
This run predates the trait opacity change. Recheck these results on the
combined tree. Float bit patterns now run through checked erasure under
both sharing policies on C, Cranelift and LLVM. Three derived-class tests
passed. Remaining migration work includes generic slices, text, character
conversion, older proof and generic tests, tooling and generic queries.

### 2026-12-14, closing dependencies and testing the replacement

- `proverb-types` no longer imports `proverb-core`. Trait queries use
  declaration data and a shared first-order unifier. The 79 type tests
  and two unifier tests passed. The old solver still has other callers.
- Chapter 13 now runs the array/slice, borrowed text, name binding, float
  bits and native ABI tests. The two ABI tests include generated aggregate
  layouts and a trusted import. All passed, along with seven focused driver
  tests. Parallel source elaboration and C output determinism passed on
  the revisions where those tests moved.
- A character snapshot carries evidence of both the upper bound and
  exclusion of the surrogate interval. The runtime representation is
  unchanged. The checker, printer and round trip matched all 820 Lean
  programs through 40cb42b6. Source boundary tests and the C, Cranelift
  and LLVM character runs passed under both specialization policies and
  both optimization settings.
- Preserve the requested access even when a match binds no names. A
  conflicting shared alias is rejected. Assignment through the original
  place remains possible in an arm without pattern bindings. The four
  typed-tree and coverage tests passed again.
- Source opacity exposed a problem with trait restatement. The decided
  explicit-opening case passes. The negative source suite passed, and
  the positive sweep at 40cb42b6 differed from the recorded gaps only on
  `range-loops/within-kept` (P0900 instead of P0312). Keep it visible.
  Direct written-out laws and postconditions now use checked equations
  at the interface. This covers direct applications on concrete
  implementations. Nested and generic cases need further work.
- Contract comparison must align binders by position. Otherwise exchanging
  the two argument names can make an implementation that returns the
  second argument satisfy a trait that promised the first. The two new
  Lean fixtures exercise both directions. Five focused source tests passed
  through 88027b38, including renamed inputs and a wrong postcondition.

### 2026-12-14, proof flow, evaluation order and diagnostics

- Through 4b57b1d3, all eight foreign-interface tests, three fixture sweeps,
  six character, ABI and derived-class tests and 19 source execution tests
  passed. The positive sweep matched the recorded 85 gaps. It does not
  mean all decided positive examples are accepted. The 822-case Lean
  check, print and round trip comparison includes the two contract cases.
- Foreign publication now starts with checked source and the driver's own
  interface selection. The invalid publication tests edit that emitted IR,
  replacing five retired JSON inputs. Each backend and the header generator
  must reject the bad interfaces.
- A proof-valued block can execute statements before its final proof.
  Conditional branches pass explicit evidence, including older snapshots
  when an assignment intervenes. The loop and branch tests check both
  successful use and rejection of stale evidence. The branch review suite
  caught missing facts after an early return guarded by a disjunction.
  Both operand facts now reach the surviving path. Corrupting an unused
  proof at the shared continuation is rejected. All three review tests
  passed at 67f813cc.
- Index and range obligations retain their source nodes even inside a call.
  The old two-access case already implies the second access is in bounds.
  Check the arithmetic obligation there and use an independent second index
  to test where the bounds error points.
- The integer diagnostic tests follow the V0 rules. A shift count below the
  width does not establish that a left shift fits. A right shift is total.
  Signed remainder still excludes MIN % -1. All five tests passed against
  the Chapter 13 driver in the migration check.
- The arithmetic runtime suite exposed a delayed read of a left operand.
  Read values before later operands can write their places. Evaluate record
  fields in source order, then order the values for Core. The source test at
  77ea75c2 proves the old value was used in arithmetic, calls and a reordered
  initializer and rejects a claim based on the changed value.

Remaining consumers include the generic execution suite, target assumptions,
generic and logical elaboration tests, the older model comparisons and the
benchmark and proof tooling. Repeat the release and model checks on the
combined revision before retiring those implementations.

### 2026-12-14, runtime checks and logical witnesses

- The 142 driver command tests at 7b538607 had two failures involving
  derived comparison relations. At c5435b08 both passed, including a
  handwritten lookalike that must stay opaque. Provenance comes from
  expansion, never from the spelling of a method.
- The nine foreign-interface tests and both integer suites (five driver,
  nine execution) passed in migration runs. Test the declared dynamic
  checks explicitly. Bare, unproved arithmetic is a source error. The
  runtime harness exercises both representation policies, C, Cranelift
  and LLVM with and without optimization, and portable wide arithmetic.
  Large arithmetic contexts, especially signed 128-bit minima and field
  updates, can still make proof search very expensive.
- All 29 source execution tests passed in the run behind 66275d98. A
  zero-length shared copy can have null addresses, so the C and Cranelift
  backends skip libc for this case. Owned root permissions now flow to
  live join parameters, including loop exits and back edges. Borrowed
  permissions retain their existing Core rule.
- The executable sweep at 7b538607 had eight failing programs. Seven
  passed after migrating compiler-only proofs, using the selected
  operation in the two where-bound examples, and checking concrete
  opening equations separately from the abstract reflexive law. No
  decided input or expected exit changed. The last program exercises
  a written precondition. At b58c7222 each contract entry carries its
  own equation so identical bodies cannot select the wrong predicate.
  The three focused restatement tests passed.
- Check logical defaults against the preceding fields of the interface
  even when unused or overridden. Preserve the receiver's snapshot as
  a distinct logical argument when a member requests it. The focused
  scalar, aggregate, generic default and invalid default tests passed.
  The concrete projection tests cover a generic implementation whose
  associated type is itself a projection on a parameter.
- An empty field omitted from the positional library encoding caused
  fresh processes to rebuild the standard library. Stopped those runs
  and restored the field at 47852648. Rerun the library round trip,
  executable sweep and target-width tests on the combined revision.
- At b74d484d all three driver verdict sweeps and both runtime tests
  passed, including restated contracts. All seven target tests passed
  with the final receiver test moved to Chapter 13 at 439b7613. The
  library round trip also passed. The 32 source execution groups still
  had one failing generic wrapper.
- 4887fffd and 9f677b34 preserve bounded snapshots and proof types,
  use final snapshots in exit contracts and instantiate forwarded
  logical outputs from the call's selected evidence. All 38 source
  execution groups through these cases passed in release. A concurrent
  build picked up the new loop regression with the earlier type checker
  and failed that test. The matching focused debug run passed both loop
  tests. Rerun the release suites with all 39 groups at fe3a4650.
- 5fb511b0 passes negated scalar conditions as checked loop exit proofs
  when there is no break targeting the loop and no else block. Nested
  breaks stay local. Compound conditions and calls need separate work.
  Removed one rejection from the positive gap list pending a full sweep.
- 0688aaae and 245f3e52 replace the old benchmark generator, bindings
  and diagnostic Core JSON. Both benchmark shapes round trip and erase.
  The release small workload passed all eight configurations. C,
  Cranelift and LLVM each linked both profiles for two generated functions.
  All four diagnostic examples produced their expected emit-c results.
  The separate elaboration benchmark needs standard names at resolution.
  The historical benchmark data uses different workloads.
- ea9bc1af fixed the separate elaboration benchmark by resolving its
  standard names. Both benchmark tests passed. 9c03afa9 compares the
  production unfolding policy to Lean. All 38,416 cases agreed. 4bc1788d
  authorizes the selected implementation even when two implementations
  share the same receiver constructor. Reversing source order preserves
  both allowed and denied openings.
- The release run through 5de48653 passed 143 driver integration tests,
  three verdict sweeps, both runtime sweeps, 135 elaborator unit tests,
  39 source execution groups and 34 type integration tests. That includes
  both new loop tests. Partial move, join and unrestored argument examples
  each check their own code and have a positive control.
- 0dde77bf checks associated output bounds even on unused implementations.
  The type suite passed 85 tests in debug. 476bbbba moved 16 generic tests
  to Chapter 13, all passing against the earlier release libraries. For
  the branch join, RFC 0074 requires dropping the value only on the path
  that retained it. The test now inspects that drop and rejects a later use.
- 5cb84e9a treats never as the empty type in the model and compiler.
  The Lean build passed. The exporter was filtered to the four new cases,
  two accepted and two rejected, with byte-identical shared prelude.
  The Rust test checked the source and rejected both a forged unit return
  and an empty match after adding a variant. Full corpus comparison pending.
- b779c1e7 checks ordinary implementation where predicates during method
  selection. The focused test passed with and without local type retention.
  Next check the full release suites, marks and diagnostics against the
  shared reporting path. Abstract Copy and runtime member evidence for
  associated outputs still block removal of the remaining generic tests.

- The three 826-program comparison tests passed (admission, printing and
  JSON round trip). The conditional selection tests pass with and without
  evidence. Declaration tests now distinguish malformed class arguments
  from usable trait bounds. The latter check type selection only. An
  inline bound on a trait parameter with a default method can still fail
  the Core signature check where a where-clause spelling passes.
- The 13 source programs assembled by
  `typed_charter_members_erase_in_both_profiles` need migration as complete
  programs. At 4d2608da all 13 failed the source check. The first two
  lower permission steps with all type arguments converted to logical
  parameters, but trait dispatch requires Self as a type parameter.
  The others encounter indexed declarations, out-of-scope names or
  unsupported permission types. These execution cases are separate
  from the deferred litmus gaps.

- The release single-file, unfolding and negative sweeps passed with the
  shared source diagnostics. The new multi-file sweep uncovered exactly
  the two missing result guarantees in [assurance arithmetic](assurance-arithmetic.md).
  Nine inputs pass intact. For both exceptions check the failed addition's
  line, P0312 and width obligation, then supply a result guarantee in
  memory and require success. All 11 controls passed on rerun. The
  decided sources are unchanged. Removed the legacy elaboration snapshot
  and its runner after checking these cases.
- Through 2e8e1269 the four driver source sweeps and all five mark
  tests passed in release. The snapshot has 39 more correctly located
  marks and lost none. The compiler-vocabulary list shrank from 15 to
  three. The omitted unit result of a bare `break` caused a spurious
  uninitialized read even with the kept proof reassigned. The checker
  now distinguishes a stale proof at a jump from a missing value.
- 6b4fa7d6 handles a proof helper in a logical default by abstracting
  projections from the incomplete witness. The kernel checks the
  specialized proof at the helper's declared type and the caller's
  arguments. Six focused tests passed, including 16 permutations through
  two helpers and the overridden case. Helpers requiring the full witness,
  recursive helpers and pending holes are still outside this translation.
- 23899cfa moves all but P0224, P0321 and P0322 in the diagnostic
  documentation to shared reporting. The examples for C publication
  require the same foreign declaration checks as the driver. The rule
  check reported zero errors, 51 RFC fixtures pending syntax and 258
  of 790 rules without a decided example.
- Permission lookup follows `fn.contract.find.choice` in chapter 18.
  [RFC 0003](../design/rfcs/0003-fungible-contracts.md) explicitly replaces
  the uniqueness rule still printed in chapter 4. It also retires
  `fn-contract/perm-ambiguous.reject.prvb` as an ambiguity test. The
  source still omits an index and must not silently pass. Preserve that
  decided input here and leave the editorial migration to design work.
- 5a1b894e and 3d9147a6 determine lifetime arguments before lookup
  and pass owned permissions as explicit Core arguments through joins,
  loop heads and exits. Lending survives a join without a new binder.
  The original path forgot owned entries at joins even when both
  incoming paths held the same one. Check disagreement before inserting
  drops so an attempted cleanup cannot hide the ownership diagnostic.
- The old test `erased_steps_move_and_return_owned_alive_permissions`
  also expects P0320 for leaving an unused owned `Alive`. P0320 is
  retired. [Chapter 8](../spec/08-permissions.md) makes permissions
  move-only unless declared `!Discard`. [The declaration](../std/lifetime/lifetime.prvb)
  lacks that attribute, although the rationale of RFC 0052 describes
  it as linear. Follow the declaration and require ownership for moves
  and promised outputs. If every lifetime must be explicitly ended,
  change the library declaration and review its consumers together.
  Do not add a special rule for the name in the compiler.
- A single ordered list now tracks permissions from contracts, records
  and erased steps. All 25 targeted generic tests and five mark checks
  passed before moving the path disagreement check ahead of cleanup.
  With that diagnostic ordering, `xtask check` passed all diagnostic
  pages without the old elaborator (790 rules, 498 examples, 195 issues,
  zero errors, two existing coverage warnings). This removes the
  diagnostic runner's fallback, not the other legacy test consumers.
- The final three message leaks were a repeated label about the other
  operand and an internal rule reference. With the same banned words,
  the release message audit now reports zero leaks, and the four
  comparison snapshots and the class diagnostic were updated.
- Contract calls reserve written permission arguments before implicit
  choices. Step and runtime outputs get distinct locals, even without
  names. A cached call carries declaring tokens relative to its body,
  tested by inserting another function before it and changing worker
  count. A name after `#` has no `mut` syntax. An owned contract
  permission can be borrowed exclusively by name as well as implicitly,
  without making its binding assignable. Shared inputs stay shared.
  The 27 release generic tests, five mark tests, UI and replay checks,
  workspace Clippy, and diagnostic examples passed. The older composed
  test also covers an accessor holding a loan, still to migrate.

### 2026-12-14, PR #242, owner review

The [review ledger](chapter13-migration-expectations.md#owner-review-ledger)
tracks disputed behavior and fixture changes. M1-01 supersedes the earlier
recommendation to follow the Alive declaration. P0311 explicitly carries
the obligation forward. Both empty-body probes in the [decision
issue](alive-linearity.md) passed, confirming a real difference from the
older compiler. Keep the old rejection pending resolution.

### 2026-12-14, PR #242, permission regression suite

- 638ee9d3 keeps a permission loan until its accessor releases the view.
  9acd6e30 removes the assumption that an empty helper may discard Alive.
- 36c06f3d covers the first two of the thirteen assembled charter sources.
  Written logical arguments now reach checking. Both a bare key and a
  braced one must match the deed. The negative test requires P0200 at
  the call. Exercise a concrete call, a generic caller and a relay with
  an override and a real default. Check that the member is absent after
  erasure and that execution returns 42 with both representation choices,
  both optimization settings and C, Cranelift and LLVM.
- 40981e5c keeps the portable judgment unchanged for cycles among erased
  helpers and attributes the error to a source helper reaching the cycle.
  All 30 generic, five mark and 40 execution tests passed in release.
  The eleven remaining assembled charter sources still require work.

### 2026-12-15, PR #242, CI measurements

- [Instruction gate](https://github.com/nikhilgarg28/proverb/actions/runs/49432267629/job/152160425443)
  at 02c8ca05 against main. Resolution grew from 428,188,634 to
  471,854,283 instructions (+10.20%). Types grew from 3,948,077,365
  to 5,098,883,039 (+29.15%). Both exceed the 5% limit. The mixed
  package repeats the litmus corpus 20 times. Profile repeated lookup
  and generated comparison implementations on that input before
  attributing costs. The elaboration workload changed. Do not count
  its lower result as an offset.
- The runtime benchmark job timed out on its first object at both
  86b0ca37 and 02c8ca05. 4e4313c6 charges checked host library setup
  to a separate command. All kernel builds still have 120 seconds each.

- The [workspace run](https://github.com/nikhilgarg28/proverb/actions/runs/49432267629/job/152160289676)
  passed 1,365 of 1,375 tests run and skipped four. The new Alive test
  passed. See M1-13 through M1-17 for follow-up. For the other legacy
  deed errors, pass both shared arguments by reference so the return
  obligation is reached, and check the current P0210 wording.

### 2026-12-15, PR #242, frozen source replay

- d00607bb froze 1,459 distinct inputs at 8e4faff2. Replay with
  `cargo test --release -p proverb-testkit --test source_parity`. The
  oracle includes legacy source fact scopes. See the testkit README for
  capture limits. Each input retains its original source and outcome.
- 5d68590e recovered two diverging initializer programs. Of 616 original
  successes, 349 check unchanged. b178c40a demonstrates six further cases
  after updating only the built-in spelling. This leaves 261 to reconcile.
  The 267 raw differences include those six. Keep both counts visible.
- eef1874d and 56e09ccf restored eleven of the 35 lost rejections. The
  next review reopened the two apparent conversions in M1-24 and
  restored the original rejections. Shared rejection alone does not establish
  agreement on the cause. Runtime fixtures, diagnostic marks, direct Core
  checks and removal of legacy consumers remain independent gates.
- [Runtime benchmark validation](https://github.com/nikhilgarg28/proverb/actions/runs/49454750003)
  fails on the Fibonacci entry's missing Abort permission. An exported
  function cannot require that permission. A scratch probe replacing the
  assertion with a range guard revealed unproved arithmetic in all six
  kernels. Preserve the input domains and checked arithmetic when migrating.


### 2026-12-15, PR #242, order of work after the parity review

1. Resolve the original 35 extra acceptances by cause. The old checker
   sometimes reported unsupported syntax, so compare reasons as well as
   verdicts. Keep positive and negative controls for each decision.
2. Classify every positive gap against current rules before expanding
   coverage. Keep original inputs and decisions available for review.
   dca86add restores the explicit loop contract rule. Ten cases in four
   primary tests depend on the retired rule. The arithmetic programs in
   M1-05 remain gaps and receive no additional facts in the harness.
3. Report unchanged positives by primary test. With 426 such origins, the
   pre-reversal baseline is 233 passing and 193 affected. Include a
   separate executable comparison and diagnostic marks. A rejected
   program must fail where the intended rule applies.
4. Replace resolver-generated comparison source with macro expansion.
   Use resolved language items and solver evidence for standard types
   and methods. Keep the library's checked source templates separate
   from compiler derive expansion.
5. Profile the mixed package before pursuing the 5% instruction gate.
   Keep incremental work and Jitter paused until the correctness and
   performance gates are met. Remove the old compiler only after its
   consumers have migrated.

### 2026-12-15, PR #242, mixed package profile

Measured locally after the loop, linear enum, signature and unfolding
changes with a release xtask and Valgrind 3.24.0 on the same 20 copies
of 498 litmus files used by the gate. Run Callgrind on
`xtask bench-one <package> <resolve|types> 1 once` with
`--toggle-collect=*bench*measured*`. Use
`callgrind_annotate --inclusive=yes` for the following breakdown.
Inclusive costs overlap.

- Resolution took 471,586,399 instructions. Comparison derive expansion
  accounted for 33,285,295 (7.06%). Edit distance for name suggestions
  accounted for 49,242,560 (10.44%).
- Types took 5,156,124,851 instructions. Building the solver environment
  in `Builder::finish` accounted for 55.35%, including 46.60% in
  `Builder::declaration`. Normalization accounted for 21.12%. Trace
  repeated declarations for the same application and eliminate
  unnecessary construction before tuning the solver itself.
- These are current costs. Isolating a regression needs the corresponding
  baseline. CI remains the authority for the 5% limit.

### 2026-12-15, PR #242, frozen sources after restoring explicit proof rules

The full replay after M1-34 agreed on rejection for 24 of the original
35 disputed inputs. That includes one moved-parent
diagnostic still reported by Core and an unsupported receiver. The status
of a rejection and the quality of its explanation are separate gates.

| Primary origin | All positive variants accepted | Affected |
| --- | ---: | ---: |
| logical | 148 / 277 | 129 |
| generic_execution | 3 / 55 | 52 |
| generics | 0 / 1 | 1 |
| charter | 2 / 13 | 11 |
| litmus | 77 / 80 | 3 |
| Total | 230 / 426 | 196 |

340 of 616 unique positive sources pass unedited. The four driver source
suites and five execution tests passed at this checkpoint, including 93
programs with four runtime configurations each. These are different
corpora. No runtime conclusion follows from the acceptance table.

#### Positive migration inventory

IDs below are unique prefixes in the frozen inputs. Keep all 276 raw
disagreements visible, including migrations. A retired construct can hide
a second, current defect. Recheck the rest of each input after migration.

- Explicit exit contracts (M1-25). The ten archived positives from the
  initial loop review were 1b2587, 237003, 2bd296, 2e8341, 4a9887,
  624ec2, b79ebd, b7b754, e2b262 and f70158. Six more sources rely on
  the same retired inference for compound conditions. These are 2beed3,
  530d40, 8d3fcf, 8e7c21, c73214 and f07260. For example, 530d40
  asserts a disjunction after a loop guarded by a conjunction. Require
  an explicit guarantee. The other four inputs containing while
  (026ddb, 8ad4bc, e8d9f5, edc853) do not make that inference.
- Final values (M1-21). All sixteen below use the old call spelling in
  contracts. Use the final! form. Six have dedicated execution checks in
  mutable_final_spelling_migrations. The other ten still need independent
  coverage of their mutable-place, accessor, guard or loop behavior.
  The full set is 011a8e, 258ea2, 2e18da, 4ce7c8, 52df3f, 53714a,
  6f91dd, 6fe75e, 7b217d, 9706a2, 9d7f34, afaf01, b5c3f0, e501ea,
  ef3cde and ff3220.
- Arithmetic contracts (M1-05). Keep both multi-file originals
  2747fa and 6e9ef5. The missing range evidence needs a source decision.
- Abort authority (M1-46). Under
  [fn.entry.roots and ops.abort.authority](../spec/18-proposed-fungible-contracts.md#root-permissions),
  an executable lists Abort by value. 2d04a2, 33a939, 939578 and d19e48
  assert in main without that grant. 356c8d and fe97e0 assert in an
  ordinary function. 7f29c8 and d2ffff abort in a helper. Those four
  helpers need a borrow, threaded back to any calling entry. Keep the
  proof scope, match transfer and record ownership tests after migration.
  This group spans seven primary tests. Do not grant Abort to an extern
  definition to make a benchmark pass.

The 40 sources with obsolete or missing requirements belong to 27 primary
tests. Count the two arithmetic cases separately.

#### Lifetime and lending review

These 18 additional inputs cover 15 primary tests. They exercise operations
the old path supported. Keep the underlying operations under review even
when a fixture also needs migration.

- Current [using blocks](../spec/32-proposed-using-blocks.md) include
  shared lending with generic record, enum and slice projections (008a9d,
  39cffc, c4475a, f9a1bf, 1710b8), indexed model projections (17252e),
  nested scopes and nonlocal exits (6b17ff), mutable dereference (d02d8d)
  and borrowing permission evidence in a scope (038bd4, 3f5b98). Test
  the projected place and final value, including the out-of-range
  fallback. Do not substitute a copy for a borrowed place.
- Mixed case 1a74f5 exercises mutable lending and freezing. It also adds
  two to x after comparing x to the return of write_through. The
  signature does not establish that either is 40. Supply the missing
  range evidence separately from the lending test.
- Current owned transfers (0a247c, 2f3a5f, 5191d6, ba6ef2, 283b29)
  move Alive through a field, a branch, a call or a return. Keep the
  obligation on each reaching path. A call may borrow it before moving
  it. Recheck the standalone permission return in ba6ef2 against the
  logical call result convention. Never mark Alive as Discard.
- Keep the pure opaque key and explicit rewrite in 17ae0d. The runtime
  result restriction in M1-45 does not apply. In b6885d keep the
  explicit Dead proof and model projection across generic forwarding.

#### Ordered matching review

Under [ops.match.order](../spec/31-proposed-patterns-and-matching.md),
a guard sees shared bindings, and successful selection commits the arm.
Keep these eleven inputs from ten primary tests.

- The five P0311s need an ownership trace. 0fd211 observes a nested
  Ticket through a shared borrow before redemption. 5cb872 consumes a
  Ticket or passes the nested remainder to finish. 5db4d1 and d624dd
  inspect only the matching variant and pass the original to unpack
  on fallback. bface1 mutates the binding only after success. A fallback
  that explicitly passes the parent onward is different from silently
  dropping it. Retain the rejection control for an unused linear enum.
- 1a8121 and d8028a cover nested matching with and without Copy.
  364c72 and 81bd57 preserve effects on unrelated locals. In 81bd57
  the guard can exit early and borrows s despite the mutable binding.
  None require mutation of a guard binding.
- 58861d and d6607c name the selected pattern fact and prove reflexivity
  of that fact. Check the proof scope and the transfer independently.
  The failed guard's proof must not reach the next arm.

#### Charter and permission review

118 of the original 276 gaps from 79 primary tests use the Piece setup
ending with empty_is_valid<Piece>(). The setup implements the laws of
[perm.charter](../spec/08-permissions.md) with explicit rewrites. It is
also present in previously passing tests. Rejecting the common prelude
would obscure the actual coverage. The following groups identify the
current behaviors to retain by the additional declarations after that
setup. Exclude 283b29 and d2ffff, reviewed above. These 116 sources have
77 distinct primary owners. Counts of owners across rows overlap.

| Additional record or enum | Inputs | Primary tests | Behavior to preserve |
| --- | ---: | ---: | --- |
| None | 48 | 28 | Select the indexed Deed, track each move or loan and check proof results at the call. |
| CapturedRight | 27 | 19 | Require a Fungible witness for contract entries. Keep a field proof tied to the snapshot at the read. |
| Right alone | 18 | 10 | Transfer the record as a whole or destructure it. Require evidence for changed indices. |
| Wrapped alone | 10 | 10 | Check branches and loops over an owned record and preserve shared or exclusive projections. |
| PackedRight | 4 | 4 | Preserve key, count and evidence with the deed through shared calls. |
| Packet | 3 | 2 | Select the owner and its indices at an inherent method call. |
| Key and Right | 3 | 2 | Keep the projected key and the proof of agreement for opaque records. |
| Other and Key | 1 | 1 | Distinguish assets of separate charter types. |
| Alternate and Wrapped | 1 | 1 | Use each concrete charter witness at its own instantiation. |
| BoundedRight | 1 | 1 | Check CarrierModel before normalizing the associated output. |

Specific checks for future migrations

- In 87da51 reserve the explicitly named owned input before selecting
  the shared one. In 8d6aca and e5a029 check the selected identity, not
  just that some deed remains. In 517663 the unnamed returned permission
  can meet the caller's output. Apply
  [fn.contract.find.choice](../spec/18-proposed-fungible-contracts.md).
- e5091d has an actual proof of equal indices for the typed move.
  [perm.index-eq](../spec/08-permissions.md) allows that proof. Keep
  omitted-argument lookup exact.
- The three CapturedRight snapshot programs 510e23, b3d8e2 and d5db5d
  have no contract entries. For the other records distinguish a contract
  on a proof about the record from passing the record in the contract.
  The former does not require the record itself to implement Fungible.
- In a06b6b the snapshot of a primitive Deed is unit. The original
  permission remains available to validate. A snapshot never confers
  ownership.

#### Proof and contract migrations

- 41bf80, f00140 and 71227d declare refl but never call it. Rewriting
  related to the selected relation does not prove that relation.
  Call T::refl(x) in identity. 4d45a7, 800ada and d3e14d need the same
  change for max. Comparison supplies the cross-operand inequality.
  The chosen operand still needs reflexivity. Call the appropriate
  law in each branch. Keep 99cff3 as a current control with an explicit
  call. Do not extend [logic.hole](../spec/05-logic.md#holes) to search
  arbitrary trait members.
- 6e45c5 combines ordinary overwrite tests with replace_loop. The
  assignment x = b in the loop does not export x === b. Give that
  guarantee at break under [ops.loop.gives](../spec/40-proposed-loop-exits.md).
  Keep the self-assignment, consume-before-replace and borrowed overwrite
  cases separate from this change.
- The parser accepts both prove and prove! on this branch. Where an
  archived test uses the old spelling, use prove! in a new example as
  specified by logic.prove. Do not infer that a spelling change fixes
  an obligation, or rewrite the archived inputs.

#### Remaining current behaviors

For each group preserve the listed behavior in a focused test even if
a larger input needs separate proof or spelling changes. These are
review decisions about the language feature, not assertions that every
line in a legacy program is valid.

- 00468b and a123eb use a checked default across a file boundary and a
  default calling a required method. Reuse the proof checked in the
  defining scope. Do not unfold a private body at the caller.
- 15b4aa and d0934d use an associated output for dispatch and a Copy
  bound on that output. 61ac92 and 6cb6cc carry an explicit law through
  a wrapper. Compare generic methods up to renaming U to V while still
  checking the declared contract. 5cf750 keeps the receiver on a
  proof-valued argument.
- 3cf25a, 6cde08 and 25fe37 access disjoint fields while one is borrowed.
  Check overlap on places, including the writes in a failed guard.
  2ebb38 takes a shared view at the original index. Later writes to the
  index variable do not retarget the alias (values.alias.fixed).
- 00cfc3, 14e61e, 196b4e, 2519ba, 252801, 3c014e, ccf78b, d2d427,
  fbb21b and fc0961 require ordered selection, facts about earlier failed
  arms or constructor evidence. Distinguish inspecting the tag and then
  returning the parent from moving a payload and using the parent again.
  Keep the latter rejection. Test named facts against the value at
  selection, including when an alias changes later.
- 34d4ec, 421420 and d53725 use constructor facts in logic. 632808,
  a58123 and c1c1d0 match snapshots of enums. 46caf6, 8ad4bc, e8d9f5
  and edc853 require model evidence through joins, returns and loops.
  A value unchanged across a loop keeps its evidence. None authorize
  exporting a negated loop condition.
- 08fce3, 888d21, c67e3a, c9bf38 and cc5cb5 introduce or eliminate
  declared propositions. Respect visibility, recursion and proof erasure.
  93cfbb eliminates False, including a proof obtained from a call.
  b3bd41 checks quantified proof closures against the written domains.
- 154ee8, 3daca0, 467d0a and 8c2ab9 borrow copyable logical values or
  use the Fungible proof, including aliases and unit. 463539, bd7df9
  and e0e4c7 require unit handling for omitted and explicit arguments
  (fn.contract.unit), including distinct mutable temporaries.
- 22e627, 55695b, 85a64a, ac78a3, b77ade, cd925d, e65267 and f1fcdd
  use dependent results, explicit borrows, or captured operands in deed
  operations. 40ee85 and a7841e exercise update and combined validation.
  Preserve the frame proof, the distinct-stake premise and the proof
  returned by validation.
- 12fed9 and 7422a7 pass written witnesses across branches, calls and
  divergence. 1e76c4, 2aff1c, d7183b and eaef6a export only the result
  of a proof block. 24323c and 6a1c9e require a fact on both paths of
  a join. 5ff4ba keeps the evidence about the captured version across
  reassignment of the mutable local.
- 15870d, 1dee80, 252f7b, 50b9d2, 6a76ad, 8f0d87, b288f6, ce64f6
  and ce98e7 use facts, explicit proof terms, computation or linear
  consequences. Keep the procedure boundary. A proved equation alone
  does not rewrite a later goal.
- 6bcb31, 6bec69, 7371d7, 8975ec, c4f140, f692e6, f6e473 and fd24ae
  use explicit unfolding, scoped rewriting or transport. Keep an
  exported proof and end the rewrite at the block boundary. In fd24ae
  check each comparison against its selected model relation.

#### Disposition at f7969a1e

The positive inventory covers all 276 inputs. 50 from 34 primary tests
have a specific migration or source decision (16 loop conditions, 16
final spellings, eight Abort contracts, three arithmetic obligations, six
trait laws and one additional loop guarantee). Preserve the underlying
current behaviors in the other 226 inputs from 165 primary tests. Three
primary tests have variants in both groups. This is a first review of
the intended behaviors. Recheck each original before changing its status.
Do not subtract a migration from the raw gap count.

Among the original 35 extra acceptances, 30 now reject. That includes
unsupported cases. Preserve the five reviewed differences in the raw
manifest with their controls in the source replay and driver tests.

| Input | Why acceptance is intentional | Control |
| --- | --- | --- |
| 026921 | Decidable natural equality in logical control flow | Both results and false branch proofs |
| 471c47 | Constructed receiver selects an override | Recursive dispatch without the override |
| 5ec2aa | Generic model capture with Copy evidence | Missing evidence and a false result |
| af1aec | A partial argument list uses a logical default | Missing default and wrong class |
| ded4b4 | A header can be checked separately | Missing build binding on C and Cranelift |

Run source_parity with --nocapture for the exact source IDs grouped by
first diagnostic and primary test. A shared failure can hide a second
cause. For example, the initial pure-carrier check obscured 118 existing
gaps and broke 15 accepted charter programs. It was revised before
committing. Do not use diagnostic groups as an acceptance oracle.


The full replay at f7969a1e matched the manifest. 230 of 426 primary
tests still pass all variants unmodified. P0900 is the first error for
207 inputs from 153 tests. Its largest groups are a name bound outside
the declaration (42 inputs, 28 tests), an untyped proposition in a proof
type (21 inputs, 15 tests), an unresolved call (19 inputs, 17 tests)
and an unsupported permission type (18 inputs, 15 tests). Inspect the
binding and type information at typed export before adding new checks
downstream. P0312 accounts for another 42 inputs.

The four driver source suites and six runtime tests passed, including
the binding control for ded4b4. The parser reference agrees on 5,868
trees and 14,107 rejections. Configuration agrees on 1,024 predicates.
After e42128d5 the resolver comparison disagrees on four of 889 programs,
all involving generated comparison implementations. The earlier type
comparison found 12 disagreements at each width. Repeat both comparisons
after the macro migration.

### 2026-12-15, PR #242, index binding and comparison requirements

At 1398aab4 the 1,459-input replay kept every recorded outcome.
46 positive gaps changed first diagnostic. Of the 42 inputs reporting
a name outside the declaration, 26 now stop on an untyped expression,
12 on an indexed logical struct, two on deed contracts and one on a
proof type. Only ac011a still reports that name error, on a proof
returned through a permission argument. Three other inputs changed
from a function scope error to a call error and two reached the
indexed struct check. Keep all 276 gaps open. Exporting the declaration
is only one step toward checking a permission program.

Both widths now agree on Budget. At 1398aab4, Lean resolution disagreed
on four of 889 programs and types on 11 of 889 at each width.
69fa6626 removes the aggregate shortcut from both models. The 13
comparison and type decision tests pass, including a library whose
equality implementation imposes a different requirement. The three
type dump updates track std attribute line offsets.

### 2026-12-15, PR #242, logical field expectations and Lean lookup

The type checker used to ignore the expected type of an erased field.
A numeric literal in a logical record could stop at export and a Boolean
in a Nat field reached Core as an internal error. c34b6342 checks the
declared type at the initializer. See M1-52 for the positive and negative
regressions. Compared with the previous replay, the first diagnostic
changed for 30 inputs. 21 from 14 primary tests now reach a call with
permission records in its contract, eight from eight tests reach a proof
type and one reaches an indexed logical record. Those owner sets may
overlap. Five inputs still report an unsupported type. All 22 parity
tests passed with the frozen outcomes unchanged, as did 14 type decision
tests and six typed export tests. No new acceptance credit.

The comparison test in Reference.TypeDecisionsTests now builds explicitly
marked interfaces and checks that a bare enum gets no implementation
by virtue of its name. The reference builds and that test passes.
24ec6331 restores receiver-specific prerequisites in method lookup.
Across 889 programs on each pointer width, the reference disagreed on
eight programs after the change, previously 11. The optional bound
litmus now agrees. Do not count the entire decrease as fixes. Unsupported
generic query reports increased from 239 to 272 and the number of types
compared fell from 47,487 to 45,840. The report now includes the specific
unsupported reason. Investigate these omissions before claiming parity.
The comparison used the Rust comparison changes before c34b6342.

### 2026-12-15, PR #242, evidence in tuple results

The first proof-type error on each of 30 inputs at c34b6342 occurred
in a block returning several results (14), an explicit returned tuple
(six), a record pattern (eight), a record initializer (one) or a
higher-order proof argument (one). The location is where export stopped.
In particular, a body and its caller can both need the same fix.

eee610ea retains the propositions of tuple components. The full replay
against the previous inventory reported exactly one changed outcome.
ac78a35ce8db834639b8, the sole positive variant of
logical::source_deed_primitives_track_the_selected_stake, now checks
unchanged. Its main returns 42 on C and Cranelift, dev and release.
The deed operations are in generic helpers and erase. The negative
control replaces the returned proof of the revised stake with that of
the original left stake, leaving main alone. It fails with P0312 at
through_operations. The fixture and other expectations are unchanged.
See M1-54 and M1-55.

The current tally is 231 of 426 primary tests and 341 of 616 positive
sources. The 275 remaining gaps include 50 migration decisions and 225
behaviors to preserve. A runtime tuple with proofs still stops in
elaboration on either proof order. The new typed test checks that
export preserves the actual order and makes no claim about Core
acceptance of that runtime form.

The Lean build-time tests and all 41 model executables passed locally
in batches of at most four linked executables to limit disk usage.
This covers the lookup and comparison work. It does not establish
agreement of the source references or close the generic omissions.

### 2026-12-15, PR #242, forwarding declared evidence

M1-56 recovers 3,298 type comparisons per width across the same 889
programs. The new totals are 49,138 compared types and 151 generic
requirement omissions (previously 272). Keep all nine disagreements
visible. The newly reached `litmus/logic-fn/create-is-not-a-term.reject.prvb`
has an unknown result for `Deed::create(v, ok)` in Lean and a pair of
asset and deed in Rust. This comparison concerns intermediate types,
separate from whether the source is rejected.

M1-57 left both widths' comparison output byte-identical to M1-56.
Repeating the mixed package profile above on 63b1cd30d and with the
Rust change reduced type checking from 5,176,139,244 to 4,143,554,358
instructions (19.95%). Both runs counted 1,620 errors. Inclusive cost of
`parameter_requirements` fell from 2,503,486,270 to 1,476,531,108.
This measures the change locally. CI compares the branch with main.

### 2026-12-15, PR #242, runtime benchmark exports

M1-58 addresses the [failed runtime job on 63b1cd30d](https://github.com/nikhilgarg28/proverb/actions/runs/49478751518).
The C host does not grant Abort. All six Proverb kernels now check the
input domain before computing and report failure by a reserved result.
The same 31 configurations passed local `run.py --validate-only`, including
24 new boundary checks and all timed checksums. All 12 Python tests
passed. No compiler rules, timed inputs or expected results changed.

### 2026-12-15, PR #242, name suggestions

M1-59 reduced resolution on the mixed package from 471,837,674 to
435,619,364 instructions (7.68%) with the same 2,820 diagnostics.
A trial restricting the dynamic programming table to the edit band
took 459,233,328 instructions. Kept only the simpler missing-character
filter. All 15 resolver tests passed. The preceding
[CI comparison on 63b1cd30d](https://github.com/nikhilgarg28/proverb/actions/runs/49478751480)
reported +10.32% package and +33.70% types. Remeasure both on CI.

### 2026-12-15, PR #242, declaration and operation identity

M1-60 and M1-61 passed the 141 elaboration unit tests, four driver
suites and seven runtime tests. The legacy logical suite passed 445 of
446 on the first run. Its comparison package and the conditional
comparison package now mark the language item in their miniature std
libraries. The failing contract test and both corresponding execution
tests passed on rerun. The frozen replay remained 231 of 426, with all
22 parity tests passing. The renamed reference test exercises the legacy
Core consumer. Do not count it as new Chapter 13 execution coverage.

M1-62 keeps spelling recognition of four primitive operations in method
and path resolution. Proof-slot checks, typed export and the remaining
legacy consumer use the recorded decision. The compiler and reference
tests cover six rejected spellings. The existing source judgments on
both pointer widths after M1-61 still compare 49,138 types with nine
disagreements. The [runtime correctness job on a474b81d](https://github.com/nikhilgarg28/proverb/actions/runs/49481379177)
passed. Source agreement and the instruction gate remain open.

### 2026-12-15, PR #242, solver names and logical evidence

- The 97 checks at c0670a26 passed locally across the driver, runtime,
  source replay, type decision, typed output and type suites. Runtime
  correctness and Linux C reproducibility passed in CI. This does not
  establish runtime parity for the 426 original tests.
- [CI at a474b81d](https://github.com/nikhilgarg28/proverb/actions/runs/49481379193)
  measured +7.04% types and +10.16% package relative to main. That run
  predates both the suggestion filter and the name formatting change.
  M1-63 reduced types from 4,152,680,512 to 4,000,250,099 instructions
  on the local mixed package, with 1,620 errors in each run. Resolution
  used 435,680,573 instructions with 2,820 errors. Await the branch gate.
- For M1-64 compare both widths, including all omitted query counts.
  Naively asking the generic solver about every logical relation left
  47,485 comparisons. Recovering only declared evidence still omitted
  12 types in the exact fixture under review. Reusing the same Lean
  tables as the implementation header checks restores all 49,138
  comparisons and leaves 151 generic omissions at each width.
  The only differences from the earlier report are the removal of the
  two missing P0206 diagnostics in the propositions fixture and the
  resulting drop from nine to eight disagreements per width. Name
  resolution still disagrees on four generated comparisons.

### 2026-12-15, PR #242, shared expansion inputs and comparison coverage

- M1-65 through M1-71 record the signature, receiver, macro and reference
  decisions. Both stages compare the expanded tree. The reference receives
  binding answers only for the type comparison. The expansion itself is
  tested separately. This does not implement a general shape language.
- The 889 resolution cases agree on 43,459 names and 288 errors. At both
  pointer widths the 889 type cases agree on 49,215 types, including 777
  errors at 32 bits and 776 at 64 bits. Relative to 1851b088 this adds 77
  compared types per width. The generic query omission count remains 151
  and the implementation head omissions fell from 46 to 35. Counts are
  from the token macro run before the final spelling storage optimization.
  Zero disagreements applies only to the compared observations.
- The renamed language item test checks the actual expanded method and
  bound nodes. It also tests a comment before a default type argument.
  Checking and running a written equality implementation is distinct from
  validating the law evidence consumed by the derived implementation.
- The [1851b088 workflow](https://github.com/nikhilgarg28/proverb/actions/runs/49488216674)
  passed the 5% instruction gate. Its model job failed on the frontend
  comparison. Recheck both jobs on the updated branch. The legacy
  elaborator still has nine standard item lookups by spelling. Reassess
  their consumers as part of retirement.

### 2026-12-15, PR #242, rechecking the macro and the failed CI tests

The optimized macro reproduced both reference summaries above, including
all omission counts. The four comparison tests, direct syntax regression
and 12 resolver tests passed. On the same local Callgrind resolution input,
the initial expansion took 453,136,814 instructions. Contiguous token
storage took 440,000,315, a 2.90% reduction. The comparison before either
change was 435,680,573. The earlier CI pass on 1851b088 measured +1.78%
for package and +3.73% for types against its base. Local measurements are
not the CI gate.

The three failures in the canceled repository job were reproduced or
checked against the emitted snapshot. All three passed locally after
M1-72 and M1-73. The [missing binding list](../compiler/crates/erase/tests/missing-bindings.tsv)
records a binding and the fixture's name on each line. It is checked
against eager selection for each policy, and requested selection must
still match eager selection. Missing bindings are not counted as native
coverage. Relative to 67a54618d, 20 new accepted programs include three
new calls to the unbound helper in Unicode round trips. The other 55 missing pairs are from the earlier corpus. Its
count limit alone cannot establish their historical identities.

### 2026-12-15, PR #242, computation and proof blocks

26c0d202 restores two unchanged tests from the preserve list. The
computation fixture 1dee80 returns 42 on C and Cranelift in dev and
release. The test also requires P0312 after removing the rewrite,
making both alternatives false, asking computation to use a local proof,
or changing the arithmetic answer. In c4f140 the proof can leave a block
but the equation used to produce it cannot. An additional wrong
acceptance outside the frozen set discarded a supplied proof whenever a
rewrite had identical endpoints. M1-74 through M1-76 record the controls.

The tally is 233 of 426 primary tests and 343 of 616 positive sources.
273 positive gaps remain, including 50 with migration decisions and 223
with behavior to preserve. No frozen program changed. All four source
suites, eight runtime tests and 47 source elaborator tests passed.
All 22 parity checks passed, including the 1,459-input comparison with
only those two IDs removed from the disagreement list. The 14 type
decision tests, seven typed export tests and 43 type tests also passed.

### 2026-12-15, PR #242, proofs in function types

10058023 and 0a275cd0 preserve the propositions inside an arrow and
use Core's existing equality of proofs. The first replay recovered
15870d but accepted ed981a. That second verdict was a bug. Automatic
instantiation of a function on data violates logic.hole.narrow even when
the resulting proof is valid in Core. Guarding the two implication
rules alone still left the contradiction rules. e8cf33f6 checks the
domain in all four places. The new tests include explicit application,
logical implication and two ways of obtaining a contradiction.

The frozen comparison passed with only 15870d removed in this step.
All 35 original decisions remain accounted for. This brings the total to
234 of 426 primary tests and 344 of 616 positive sources. 272 gaps remain,
50 with migration decisions and 222 with behavior to preserve. The
separate permission tuple test under development still failed at that
point, so this is a result for the comparison alone.

### 2026-12-15, PR #242, dependent permission results

2336aba6 restores 22e627 without a fixture edit. It passes its proof
and permission through a generic call, a destructuring binding and a
tail call. The main function exits 42 on C and Cranelift in both
profiles. The permission operations erase. Stale results and an invalid
proof hole have independent negative checks (M1-80).

The 1,459-input replay passed. Every variant passes unchanged for
235 of 426 primary tests. This includes 153 of 277 logical, 3 of 55
generic execution, 0 of 1 other generics, 2 of 13 charter and 77 of 80
litmus tests. Of 616 positive sources, 345 pass unchanged. Of the 271
remaining, 50 have explicit migration decisions and 221 are behaviors
to preserve. No newly accepted negative was added to the exception list.

Four driver source suites, nine runtime tests, 24 parity checks, 14
type decision tests, seven typed export tests and 43 type tests passed
locally. The Rust and Lean type reports are unchanged at both widths.
All 889 programs were compared with 49,215 types per width and no
disagreements. The previously recorded omissions remain. The PR guard
passed against 9c9c8afd3. Model CI passed on 9e9ccba4d before these
proof changes. A full CI run on the new revision is still required.

### December 15 — CI follow-up and executable inputs (M1-81–82)

On 9e9ccba4d, [CI](https://github.com/nikhilgarg28/proverb/actions/runs/49494633304)
passed the model, runtime, reproducibility and compile-cost jobs. Instructions
for types rose from 3,952,465,085 to 4,098,405,366 (+3.69%) and package
from 428,147,459 to 440,291,120 (+2.84%). Both are within 5% on that revision.
The repository job was superseded. Three observed failures now pass locally.
Two expected an obsolete diagnostic or stage. The third exposed a real failure
to substitute the arguments of a declaration-wide model. The new test checks
both the resulting carrier and the boundary with specialized implementations.

Of the five frozen non-OK sources owned by generic_execution, distinguish

- f9834f is the unchanged nested shared-reference program. Its owner checks
  exit 42, erasure and rejection of a proof about a different capture. Track
  it separately in source_parity so the original 616 sources and 426 primary
  tests remain comparable.
- 6b5ac6 is the deliberate mutable-access negative. Its owner checks P0210.
- 150eea, 2101c1 and 79da09 supply their own standard package. The normal
  litmus environment cannot measure these executions. Keep the dedicated
  tests that mark that package standard. The first is unchanged. The latter
  two now declare the PartialEq language item in their fixture.

All five owners passed together locally. These are distinct from a full CI
pass and from executing all accepted programs through Chapter 13.

The 1,459-input replay passed with 235/426 primary owners unchanged and
0/1 additional executions accepted. Chapter 13 reports P0312 on
`value === view` for f9834f. Both Lean type reports are byte-identical to
the previous reports (889 programs, 49,215 types each, zero disagreements).

### December 15 — Shared reads and proof search (M1-83–86)

All 27 source parity tests and four driver acceptance and rejection tests
passed. Of 1,459 frozen inputs, only f9834f changed its outcome. The original
primary count stays 235/426 (345/616 sources), plus 1/1 additional executable
checked unchanged. The driver reads those original bytes and requires 42 in
both profiles on both backends. Related negative examples use another
reference and must fail before erasure. Retain the original evidence and the
separate count even after deleting the old execution harness.

The proof search changes close an unintended general transitivity rule,
including a path through opaque applications. Keep the controls for Nat,
abstract logical types and record fields. The compiler-only generic symmetry
fixture now writes the rewrite itself. Range iteration still uses the
unchanged library proof. A failed library proof now identifies its source.
The remaining canonical paths at shared lifetime erasure need review before
retirement. No incremental or Jitter milestone advanced.

After the explicit symmetry migration all ten driver runtime tests passed,
including the 93-program matrix. Clippy passed for types, elab, erase,
testkit and driver. The CI instruction gate passed on 9c41a577f. The new
commits require their own Lean and instruction checks.

### 2026-12-15, PR #242, indexed permission contracts

M1-87 through M1-92 cover written contract indices, call substitution,
mutability, scope and inference from written deeds. The old exporter
could silently accept a different asset or stake. Fixing substitution
then exposed two more incorrect acceptances, an exclusive loan from an
immutable owner and an implicit return from a block that had already
ended. All three have direct rejection tests with positive controls.

The 1,459-input comparison now has 244 of 426 primary tests passing all
positive variants unchanged, up from 235. Logical tests account for all
nine gains (162/277). Generic execution remains 3/55, generics 0/1,
charter 2/13 and litmus 77/80. Of 616 positive sources, 362 pass and 254
remain. The additional executable still passes separately. No new
negative differences were recorded. No replacement source counts here.

All 17 restored sources exited 42 on C and Cranelift in dev and release.
The driver suite exercises 15. The other two, 55695b and b3fc26, declare
erased helpers but run a constant main. Their execution was checked
separately. Source checking exercises those helpers. All four driver
acceptance tests, twelve runtime tests and 32 source comparisons passed.
The CI model and instruction gates passed on baea2b77f. The new commits
still need their own checks. Keep legacy retirement open.

### 2026-12-15, PR #242, ordinary permission arguments

M1-93 and M1-94 move primitive permission parameters into the same checked
slots as explicit requirements. The original 28 first failures reporting a
permission type now split into five accepted programs, three still stopped
on permission types, eight on proof results and eleven on logical reads.
The remaining input 7f29c8 requires an Abort permission (P0224). The separate driver acceptance
list loses type-numeric/permission-field without changing its source.

The 1,459 inputs now give 248/426 primary owners, with logical at 165/277
and generic execution at 4/55. Of 616 unchanged positives 367 check. The
249 remaining gaps include 50 source decisions or migrations. The five
recovered cases include two without a source main. In particular 283b29
still needs an execution adapter for owned Alive, as the old Rust test
injected mint and redeem operations. This result counts checking only.

8d1ce2a98 passed the CI instruction gate. On the new changes, the local
four driver acceptance tests, twelve runtime tests, 34 source comparisons,
14 type decisions and seven typed export tests passed. The three restored
runnable inputs (8d6aca, dd4c2f, e5a029) each returned 42 on C and
Cranelift in dev and release. Clippy and the PR scope check passed.

### 2026-12-15, PR #242, owned indexed permission returns

M1-95 through M1-97 cover single owned permission returns and checks on
written result bindings. A function returning one such value has unit
runtime result and one explicit output after its declared gives slots.
The source return expression determines the exact token. Core checks
its transfer. No new Core rules or trust roots were added. Mixed tuples
and arbitrary computed permission expressions remain separate gaps.

The 1,459-input replay agrees with the recorded differences. The two
newly accepted sources 2f3a5f and ba6ef2 raise logical tests to 167/277
and total owners to 250/426. There are 369/616 unchanged positives,
247 remaining gaps and 1/1 additional executable. The original Alive
fixtures have no observable transfer in main. A separate source test
returns a deed after changing a caller's u32 from 7 to 42. All four
backend and profile combinations return 42.

The 3b773b773 instruction and correctness jobs passed. Each subsequent
revision needs its own CI. The local suite covers four driver acceptance
tests, 13 runtime tests, 36 source tests, 14 type decisions and seven
typed export tests.

### 2026-12-15, PR #242, data paired with checked results

M1-98 and M1-99 keep the checked output in Core, after the written
contract. Only the data crosses the runtime ABI. The output can depend
on the data, and a caller cannot change the proposition or the asset
by annotating a destructuring let. The original inputs gained nine
unchanged acceptances across three primary tests. This moves logical
to 170/277, total owners to 253/426 and unchanged sources to 378/616.
The remaining 238 include 50 source decisions and 188 behaviors to
preserve. The separate additional executable remains 1/1.

All nine and three extra controls returned 42 on both backends in both
profiles. The controls cover reversed component order and dependent
proofs. This does not implement arbitrary checked tuples, forwarding
without destructuring or reordering the evaluation of effectful data.

### 2026-12-15, PR #242, generic permission fields

M1-100 and M1-101 restore cff0be. Its two concrete charters carry
different values through the same generic record. Only the original
counts toward parity. With it the replay has 171/277 logical tests,
254/426 primary owners and 379/616 sources unchanged. Of 237 gaps,
50 need source decisions or migrations and 187 need existing behavior
preserved. The additional executable is still 1/1.

The original, a renamed parameter and a specialized unpack each returned
42 across both backends and profiles. The record tests also reject an
unbounded declaration, another charter's asset and the wrong asset of
the same charter. The other six inputs previously blocked on the missing
field bound remain open. Four stop at a borrowed permission binding,
one at a permission type and one at a runtime value in logic.

### 2026-12-15, PR #242, shared permission fields and Abort authority

M1-102 through M1-104 cover direct, named and repeated shared field
loans. The hold belongs to the existing place. Both direct and aliased
fields contribute their indices to the same step inference used for
named permissions. No new Core premise is needed. A disagreement now
uses the permission type diagnostic instead of reporting a compiler bug.

Of the eight reviewed Abort migrations, five pass after making authority
explicit. The driver runs 33a939, d19e48 and d2ffff with their grants on
both backends in both profiles. They return 42. The two generic execution
fixtures are compared back to their frozen inputs after stripping only
the new import and grant. The proof scope tests for 356c8d and fe97e0
also check that facts from inside a block or loop do not escape it.

At this checkpoint 2d04a2 still stops on a name used as a value, 939578
on dropping an associated type and 7f29c8 on returning a computed
permission. None of these migrations changes the frozen comparison.
Unchanged coverage remains 254/426 primary tests and 379/616 sources.

### 2026-12-15, PR #242, permission steps in return positions

The 7f29c8 migration now passes with both explicit Abort borrows.
The old program remains in the comparison. Six of eight Abort migrations
now have positive coverage. The two remaining programs need a logical
function value and a drop for an associated type respectively. See
M1-105 and M1-106 for the two errors that the source change exposed.

### 2026-12-15, PR #242, associated type ownership

M1-107 implements the Discard distinction in `gen.assoc.discard`. The
four new Core fixtures come from Lean. The source checks require P0311
on an illegal implicit drop, so the former unsupported response would
also fail the test. The concrete runs exercise both a trivial result
and one with a destructor. Their exit status alone cannot establish how
often the destructor ran.

This removes one obstruction in 939578. With the Abort grant, the call
to `need(&value)` still fails in Core. A reduced example with
`type Out: Read<u32>` fails identically even without the nested projection.
The trait bound currently stops at typed output. Keep the original in
the gap set until the bound can be checked at both ends. The other open
Abort migration remains 2d04a2. No change to either denominator.

### 2026-12-15, PR #242, associated type bounds

The 939578 migration returns 42 on C and Cranelift in both profiles.
The comparison removes only the explicit Abort import and entry grant
before checking it against the frozen program. Seven of eight Abort
migrations have positive controls. The remaining case, 2d04a2, passes
a named logical function as an argument.

M1-108 handles ordinary bounds projected from a type parameter with a
non-indexed trait. The existing specialization decision handles a call
that needs a table for a composite argument. This check does not construct
new logical dictionaries or provide general indexed projection evidence.
M1-109 records the separate treatment of structural permission evidence.
The standard library and the negative source tests exercise that boundary.

### 2026-12-15, PR #242, all eight explicit Abort migrations

The last case, 2d04a2, now executes its two separate files in one
package. Only the client imports Abort and names it on main. The driver
compares both files with the original before execution. This program
needed two independent fixes, M1-110 and M1-111. It returns 42 under C
and Cranelift in development and release.

All eight missing-grant cases have positive controls. They stay in the
source migration category. Carrying a result contract across the last
binding does not implement arbitrary conditional value synthesis for
intermediate assignments under `elab.join.value`.

M1-111 also restores the unchanged 24323c program. It has no entry
point. Its generic counterpart in 2d04a2 exercises both branches with
runtime assertions. The separate 6a1c9e program needs evidence at an
intermediate join and remains open. The replay now has 172/277 logical
tests, 255/426 primary owners and 380/616 unchanged sources. Of the 236
remaining gaps, 50 need source decisions or migrations and 186 require
existing behavior. The additional executable remains 1/1.

### 2026-12-15, PR #242, review of the two additional acceptances

The original 35 still split into 30 rejections and five reviewed
acceptances. Two more frozen rejections now pass. Both 58167b and
787ff3 return a local immediately after initializing it from two calls.
The written postcondition is checked on every incoming edge. In 58167b
it is equality with the input. In 787ff3 it is equality with a sealed
logical application. No opening is needed at the caller.

This is a review decision to treat an immediately returned binding like
a direct return. A separate statement after the branches cannot use
their anonymous guarantees. See M1-113 and the paired controls in
`result_joins_transport_only_the_written_postcondition`. The manifest
therefore records seven reviewed acceptances and 236 positive gaps.

### 2026-12-15, PR #242, proof entries on erased permission steps

M1-114 and M1-115 recover both original tests for proof requirements
and proof outputs on erased steps. The five sources stopped at the
signature and the two named variants stopped earlier in typed export.
All seven are in the frozen corpus. The driver runs each unchanged.
The source suite also checks the reason for rejecting invalid evidence,
a false postcondition and a proof used outside its block.

Reversing the declaration order and explicitly binding a proof by
position are extra controls. Neither increases the parity count.
Step postconditions use the existing Core obligations. No change to
the Core language, Lean model or erasure rules was needed.

The full replay now accepts all unchanged variants of 257/426 primary
tests and 387/616 sources. The 229 positive gaps comprise 179 cases to
preserve and 50 with migrations or source decisions. No negative
verdict changed. M1-116 records the independent runtime suite collision
and the concurrent rerun after isolating the fixture directories.

### 2026-12-15, PR #242, logical records with owned fields

M1-117 through M1-119 recover a4bb3f, 0a03c6, f0524f and 57052d.
The driver checked the original bytes and exit 42 in all four runtime
configurations. This closes three primary tests. The generic execution
owner of 0a03c6 has other variants still open. Totals are 260/426
primary tests and 391/616 unchanged sources. Of the 225 positive gaps,
175 retain behavior to implement and 50 have source decisions. The
seven reviewed acceptances are unchanged.

The Lean relation and executable checker now instantiate a logical
field's type during initialization. Its saved type must agree again
at pack. All 838 prior exports are byte-identical. Four new fixtures
bring the corpus to 842. Rust checks the same cases sequentially and
in parallel. The printer and serialization checks agree as well.

The record classification uses the existing erased permission record
query. It does not establish support for indexed permission records,
record arguments to erased helpers, or whole records in contracts.

### December 15 · Explicit record indices

M1-120 through M1-122 recover 1c3e41, 658c00 and ec876f. The original
sources returned 42 on C and Cranelift in development and release.
Both primary tests have other variants open, leaving 260/426 primary
tests and 394/616 unchanged sources. Of the 222 positive gaps, 172
retain behavior to implement and 50 have source decisions. The seven
reviewed acceptances are unchanged.

Opening an indexed record now requires its declared argument count in
both Core implementations. Three new Lean cases bring the corpus to
845 with all 842 prior exports unchanged. The source suite also covers
the previously untested omission on immediate unpack, including an
index independent of all fields.

Direct result indices use the logical binder's identity from the
callee declaration. Computed indices (031fac) and transporting an
index along a proof (e5091d) remain open. The generic charter variants
00c632 and 387c5d reach pack and fail the stake comparison.

### 2026-12-15, PR #242, owner review of the migration

The [owner decisions](m1-owner-decisions.md) supersede earlier judgments
about intended acceptances. Retain all seven original review examples,
including negative controls and separately counted migrations.

### 2026-12-15, PR #242, handoff

M1-123 and M1-124 add two shared pack cases (847 total), tests for
different assets and stakes, two more original runtime inputs and a
growing receiver. The two generic source probes now pass. 387c5d closes
the last positive in its owner. The owner of 00c632 still has e5091d
(proof transport). Check the full replay for additional differences.
Keep the [owner decisions](m1-owner-decisions.md) distinct from completed
implementation work. The seven historical Chapter 13 acceptances still
include cases awaiting source migrations.

### 2026-12-18, follow-up to #270

At c6b86bd08 the legacy compiler has been removed. M1-218 in the
[migration ledger](chapter13-migration-expectations.md) records how the
source corpus moved. M1-307 separates the permission cases that require
migration to RFC 0080. Use the driver acceptance and rejection lists
together with the frozen execution tests to track the remaining work.
A positive gap alone does not establish that the old compiler supported
a program. Record the old behavior and current rule before porting one.

M1-900 closes the borrowed logical receiver exception. The remaining
rejection exception at this checkpoint is a runtime type in a contract
entry. Recheck it after the standard library and contract migration.


M1-902 removes the empty rejection gap list. Of 1,106 rejection files,
1,105 must reject and the historical generic enum match must succeed under
the later move rule. This counts acceptance outcomes. The separate
litmus mark report still tracks incorrect error codes and locations.

### 2026-12-18, PR #273, audit after c0036c21c

The checklist above predates removal. Treat the 80 legacy positives, the
frozen sources and today's litmus inputs as separate populations. At this
parent the driver tracks 258 single-file and two package positive gaps.
Those counts include features neither path implemented. They cannot measure
lost coverage without a legacy verdict and a still-applicable rule. Use
M1-218 and M1-307 in the [ledger](chapter13-migration-expectations.md) for
the frozen corpus and RFC 0080 boundary. Do not restore the old permission
surface to satisfy a frozen spelling.

#### Where to verify the twelve decisions

The [source regressions](../compiler/crates/testkit/tests/chapter13_regressions.rs)
now carry several tests formerly run by source_parity. The table names the
current checks so removal of that harness does not hide the evidence.

| Decision | Current evidence |
| --- | --- |
| 1. Boolean conditions | Source regression `logical_conditions_decide_their_propositions_explicitly` |
| 2. Defaults | [Generic defaults UI](../compiler/crates/types/tests/ui/generic-defaults) plus `a_logical_default_is_checked_and_can_be_selected` and `logical_requirements_apply_to_defaults_and_nominal_arguments` |
| 3. Receiver dispatch | Source regressions `a_constructed_receiver_can_break_default_dispatch_recursion` and `mutual_recursion_across_traits_names_its_chain` |
| 4. Runtime models | Source regression `a_runtime_type_parameter_enters_a_logical_signature_through_its_model` and the M1-900 receiver cases |
| 5. Header validation | [Runtime tests](../compiler/crates/driver/tests/chapter13_runs.rs) separate missing and incompatible headers, a missing definition and a linked call |
| 6. Common facts | [Join tests](../compiler/crates/elab/src/from_source/tests/proof_join_review.rs) cover scope, versions, invalid proof search and independent checking after filling |
| 7. Dead code | Source regression `unreachable_statements_are_rejected_before_their_proofs` and runtime test `diverging_initializers_preserve_the_runtime_returns` |
| 8. Explicit equivalence | [Type tests](../compiler/crates/types/tests/types.rs) require abstract and component evidence. [Driver tests](../compiler/crates/driver/tests/build_commands.rs) check generated implementations |
| 9. Borrowed bindings | Source regression `a_let_pattern_on_a_borrowed_place_binds_by_borrow` and [elaboration test](../compiler/crates/elab/src/from_source.rs) `a_borrowed_match_checks_access_even_without_pattern_bindings` |
| 10. Explicit pow2 | Driver test `proof_slot_packages_reach_their_decided_verdicts`. M1-130 records the parser exclusions |
| 11. Loop exits | Elaboration test `loop_exits_keep_what_every_exit_knows`. M1-500 uses ordinary joins, with scope and compound-condition limits in M1-501 and M1-502 |
| 12. Origins and diagnostics | [Rendered messages](../compiler/crates/driver/tests/elab-ui), [mark outcomes](../compiler/crates/testkit/tests/litmus_marks.txt) and the vocabulary scan. Location gaps remain even with zero vocabulary leaks |

#### Verification through ee317a94a

The 67 Core tests include the 918-program sequential and parallel
comparisons. All 137 elaboration tests and 26 selected driver tests for
admission reuse, dependency edits, AOT and Jitter passed. These are
selected runs, independent of the full workspace and Lean gates.

Single-threaded Callgrind over `check_program_bodies` with a warm standard
library counted 149,336,292 instructions for 200 joins and 1,031,846,093
for seven mixed functions. The pre-M1-908 measurements were 155,705,937
and 1,403,851,519. Both workloads include proof filling on the new path.
The baseline predates the dependent tuple changes. Valgrind warned about
heap growth. These samples cannot establish the package-wide timing gate.

#### Same-parent comparison

The release driver from c0036c21c checked the same inputs with the same
target and one worker. Each binary first checked the input outside
Valgrind to populate its own standard library. The measured command used
`valgrind --tool=callgrind '--toggle-collect=*::check::check_program_bodies'`
followed by `proverb check --loose --threads 1 --timings main.prvb`.

| Input | c0036c21c | ee317a94a | Change in instructions |
| --- | ---: | ---: | ---: |
| 200 joins | 155,753,720 | 149,336,292 | −4.12% |
| Seven mixed functions | 1,397,395,828 | 1,031,846,093 | −26.16% |

The first input starts with `PRELUDE` from the join tests, followed by
200 copies of the following function, numbering the names 0 through 199.

```proverb
fn example0(b: bool, n: u32) -> u32 {
    let x = if b { keep(n) } else { keep(n) };
    prove(x === model(n));
    x
}
```

The second uses `source_program(UNITS.len(), &SPECS[1])` from
[the benchmark generator](../compiler/xtask/src/bench.rs). These are
instruction counts from one run of each input and binary. They exclude
parsing, type checking, erasure, native compilation and execution.

### 2026-12-19, PR #273 after RFC 0080 step eight

As of 5f2d58b8a the branch includes 10822aed1 and main through b3a44067d.
There is one source path. For this checkpoint use the following checks
in place of the historical deletion checklist.

- [x] Keep acceptance and diagnostic comparisons separate. The driver
  records 213 single-file and two package positive gaps. Changes to the
  language and the corpus mean that subtracting this count from an
  earlier snapshot does not give the number of recovered programs.
- [x] Restore anonymous nested shared loans. Run the recovered litmus
  under C and Cranelift and check nested borrowing through AOT and Jitter
  with independent expected results. See M1-944.
- [x] Reconcile the [Charter relay examples](charter-relay-verdict.md)
  with their intended rule in c51548a73. Keep the independent erased reborrow test.
- [x] Review the mark differences in
  M1-936 and M1-944 separately from compiler acceptance.
- [x] For any remaining suspected regression, identify the old positive
  and the applicable decision. The generic tuple witness in M1-945 has
  no recorded legacy success. Treat it as separate language work unless
  such evidence turns up.

Track reuse of typed declarations and checked results under M3 and M4.
An unchanged executable result alone cannot establish that the driver
skipped a stage. Use the [driver counters and differential checks](../compiler/crates/driver/README.md#repeated-test-requests).

### 2026-12-19, PR #273 with #270 through 914582f81

The driver checks now record 202 single-file and two package positive
gaps. The single-file difference from the parent is
`shared-permission-tuples-erase.accept.prvb`, covered by M1-944. The
11-entry change since the prior checkpoint includes changes to the corpus.
It cannot be counted as 11 compiler fixes.

The two Charter relay verdicts now differ at the intended call. All
litmus files match this parent. Keep its written-proof handling alongside
automatic search plans, preserve M1-932 in std and report failed return
guarantees in context. See M1-947 through M1-949. Variants 3 and 5 still
report argument errors before the runtime-call diagnostic.

### 2026-12-19, diagnostic and retirement audit after 914582f81

The previous checkpoint's two Charter call errors now report P0230.
For the six other marks reviewed in M1-936 and M1-944, the driver's
`permission_diagnostics_identify_the_invalid_declaration_or_call` checks
exactly one error at each offending site. Keep the original litmus marks
visible until the examples are revised.

| Example | Expected driver result and reason |
|---|---|
| record-requirement-fungible variant 3 and record-requirement-law-bounds variant 2 | P0266 at the requirement. The record lacks the required Fungible law. |
| opaque-keys-asset variant 3 | P0225 at Asset<Missing>. Missing does not implement Charter. |
| shared-permission-tuples variant 3 | P0266 at the declaration. A u32 in the group violates the contract law before the call. |
| shared-permission-tuples and variant 4 | Reborrowing the same key twice succeeds. The original lacks the other lifetime at pair (P0224). Variant 4 fails the proof at identity(41) (P0312). |

M1-945 has no legacy parity requirement. At 5105150c3, immediately before
legacy harness deletion, std/perm supplied the unit witness. The legacy
implementation check in compiler/crates/elab/src/logic/traits.rs at
1091–1103 admitted unit or qualifying named logical Copy data. The two
generic positive litmus examples exercised unit and a named type. Neither
establishes an implicit witness for a tuple of units. Keep
`shared_tuple_groups_stop_at_generic_parameters` with an explicit witness.
A future structural law would have to supply a checked proof of same.

This closes the listed retirement checks for this parent. The gap lists
remain active regression guards. Revisit any gap with a demonstrated
earlier success on a still-supported rule.
