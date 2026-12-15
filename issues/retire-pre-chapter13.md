# Retire the pre-Chapter 13 compiler

- **Kind:** task
- **Status:** open
- **Blocks:** a single source compiler for check, build, run and test
- **Rules:** `core.syntax.decls`, `elab.hole`, `fn.entry.roots`, `trust.import.roots`, `logic.facts.loop-exit`

## Goal

Have one source elaborator, one Core admission and checking path and one
erasure implementation. Keep the command line, model comparisons and
regression suite usable as each old consumer is removed. New execution
policies, storage engines and scheduling experiments are out of scope.

## Required behavior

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
- Arithmetic contracts (M1-05). Keep both multi-file originals. The
  missing range evidence needs a source decision.

This identifies 32 inputs with retired constructs and two arithmetic
cases. Continue reviewing the remaining 242 before opening coverage work.

#### Remaining extra acceptances

The manifest now has eleven. Keep the following reviews independent.

- 6e25f and ffd4d concern structural contract comparison. Permit the
  specified one-layer member restatement without general arithmetic
  conversion. Check both logical and runtime signatures.
- 12775, 5ec2a, 88b3f and a5ae3 concern the distinction between runtime
  types, their models, opaque logical values and Copy evidence.
- 67b34 and af1ae concern a class supertrait and a generic default.
  Establish whether callers and implementations enforce them.
- 02692 and 471c4 were unsupported by the old elaborator. Verify that a
  conditional on a proposition and the constructed receiver follow the
  current rules before treating the acceptances as intentional.
- ded4b needs an executable binding check. Distinguish acceptance of a
  declaration from availability at build time.
