# Reconcile the type batch with RFC 0003

- **Kind:** task
- **Status:** open
- **Blocks:** integration of the type/numeric batch with the separate contracts-and-capabilities implementation
- **Rules:** `ops.split`, `ops.int.convert`, `ops.checked.elide`, `compile.overflow`, `core.check.prim`, `core.dyn.steps`, `gen.assoc`, `gen.compile`, `fn.contract.only`, `fn.contract.discharge`, `logic.fn.kinds`, `types.ptr`, `text.char`

## Scope

Coordinate the current type/numeric batch with
[PR #46](https://github.com/nikhilgarg28/proverb/pull/46), RFC 0003, and carry
forward the arithmetic migration audit below. The owner asked to deduplicate
this work on 2026-12-02 and expects the contracts work to have its own
implementation. This file is an integration task, not a second decision
queue for the semantics covered by that RFC. Its permanent filename and
historical log are retained.

The reviewed head is `554dde7efbafcf9785174c9ab75a6334554be302`:

- [RFC 0003](https://github.com/nikhilgarg28/proverb/blob/554dde7efbafcf9785174c9ab75a6334554be302/design/rfcs/0003-fungible-contracts.md)
- [F1-F25 decision record](https://github.com/nikhilgarg28/proverb/blob/554dde7efbafcf9785174c9ab75a6334554be302/issues/fungible-contracts.md)
- [Proposed rules](https://github.com/nikhilgarg28/proverb/blob/554dde7efbafcf9785174c9ab75a6334554be302/spec/18-proposed-fungible-contracts.md)

PR #46 is open and draft. Its decision log records owner choices about
explicit type arguments, assurance as a type argument, the exemption lemma
rather than an associated `Bound(p)` type, and `Allocator::Needs`. Preserve
those choices; do not treat every F1-F25 recommendation as accepted or
mark the whole draft accepted. Fetch the latest head before implementation.
No work here changes #46's branch or claims it has been implemented.

## Ownership of the overlapping work

| Topic previously discussed here | Canonical home |
|---|---|
| Which entries `needs`/`gives` admit, `Fungible`, declaration determinacy, exact-type lookup and candidate selection | RFC 0003 F1-F9 |
| Roots, entry grants, `Abort`, and the empty token/`()` | RFC 0003 F10-F12, F18, F25 |
| Proved bare arithmetic, assurance calls, cast admission and narrowing | RFC 0003 F13-F15 |
| Allocator/container capability plumbing, host/global effects and trusted imports | RFC 0003 F16-F22 |
| Migration of decided examples | RFC 0003 F6/F23, with this task's arithmetic audit as supporting evidence |
| Direct `Proved` code versus dictionary-based generic development code | RFC 0003 F24 and its compilation table |
| Accepted target-sized integers, proof-checking target and concrete-width lowering | T12/T12a/T12b in [type-checking-choices](type-checking-choices.md) |
| Remaining numeric contracts, conversion-method coverage, and unrelated accepted type/expression decisions | The type batch, subject to RFC 0003's eventual operator/cast policy |

The former T13a `IntFrom` alternatives and local `Bound(p)` assurance sketch
are no longer competing live proposals. Their discussion is preserved in
history; do not implement them separately or ask the owner the same
questions again here. `as` in RFC 0003 is a fixed primitive conversion rule,
not a user-implemented conversion trait.

The current assurance contract uses an ordinary proof:

```rust
needs(&A::Token, @(A::exempt() || p))
```

That replaces the associated proof family and `intro`/`weaken` under review
here. `Asserted::exempted` provides the fact for an asserted caller; an
explicit assurance type argument fixes the token type. Root provisioning
is also specified there: an outside entry grants the listed roots, while
an ordinary Proverb call must supply them. The earlier comments that these
had no proposed definitions described main alone and are not current open
questions in this task.

The `char as u32` correction remains valid: `text.char` already contains
it, and RFC 0003 retains it. Pointer casts are excluded by RFC 0003 F15;
the owner's tentative suggestion is not an accepted extension. Generic
parameter defaults and generic-argument expressions have their own issues
on #46 and must not be absorbed into this type batch by inference.

## Implementation sequence and boundaries

1. Finish and accept the applicable RFC 0003 decisions and example changes
   in its own design PR. This task does not approve draft semantics or
   changed litmus verdicts.
2. Implement RFC 0003 in a separate build stream, possibly staged into
   dependent build PRs. Its first phase covers `Fungible`, standard
   implementations, declaration checks and lookup in Rust and the Lean
   frontend references. Its second phase is model first for root grants,
   abort operands and proved primitives, followed by `Assurance`, operator
   and cast elaboration, libraries, containers and foreign/global effects.
   Both phases belong to that stream, not a duplicate implementation here.
3. The type/numeric build retains the non-overlapping accepted type changes
   and T12 target handling. Independent work may proceed independently;
   overlapping call sites, contracts and examples depend on the RFC 0003
   implementation and must be reconciled once against its actual APIs.
   Stack/rebase that work as required by AGENTS.md and identify the precise
   design/build dependencies in its PR. Do not merge either stream here.
4. Reuse the required core-generics work rather than assuming it exists.
   RFC 0003 notes that #44 leaves trait laws out: checked `Fungible`
   laws and calls through generic bounds need actual support. No green
   comparison may stand in for omitted law/proof checking.

The foreground remains recording-only, the type section retains one
amended commit, and its background handoff remains paused until the
remaining batch decisions are complete. This task starts no implementation
or automation and publishes no new PR.

## Integration and verification still required

- Preserve T15's truncating signed division/remainder in both runtime code
  and logical contracts. Lean correspondence uses `Int.tdiv`/`Int.tmod`
  explicitly; solver translations must not substitute Euclidean operators.
  Signed wrapping contracts use a named Euclidean remainder instead of
  bare logical `%`. T16 requires proof excluding `MIN, -1` for bare
  fixed-width runtime signed remainder, in addition to a nonzero divisor.
  Carry that stronger precondition into the contracts and core checks;
  logical `Int` division/remainder remain unbounded and unrestricted by
  runtime widths. Do not replace the proof obligation with an implicit
  runtime guard.
- Carry T12's selected target bounds through literals, snapshots, contracts,
  proofs, core types and generated fixed-width code. Under RFC 0003,
  `usize as u64` has no obligation for the discussed 32/64-bit widths;
  do not promise this for arbitrary future wider pointer types.
- Reuse #46's proof-shaped `exempt() || p` obligations. Verify actual proof
  transport through generic arithmetic, unit-token handling, and release
  and development code generation. #46's package examples have only been
  parsed, not resolved, type checked or elaborated.
- Preserve the compilation distinction already stated in #46: direct
  operators/concrete `Proved` calls have no test in either profile;
  assurance-generic development bodies retain a dictionary and redundant
  test. This needs a justified lowering rule and measured implementation,
  not a new discussion of the policy in this issue.
- The partial type-argument spelling `u8::narrow<Asserted>(x)` remains an
  acknowledged inference/syntax gap in #46. Resolve it there or in its
  linked generic work; do not silently invent a second rule locally.
- The RFC's asserted property that an arbitrary assurance-generic body
  reaches `fail` only when its numeric bound is false is stronger than
  `fail`'s signature alone gives. If `A::exempt()` is known independently,
  a body can call `fail` even when that bound is true. The standard numeric
  implementation branches on overflow, but that fact about its body is
  not a general trait law. State and prove the appropriate property:
  no reachable `Proved::fail` under valid proofs, plus the intended
  failure behavior of each verified numeric body. This is a verification
  note for RFC 0003, not a new alternative assurance mechanism.
- Provide the F23 audit below to the RFC's migration work. It is narrower
  than all of F23: root grants, allocation/container changes, global access,
  rejected-example diagnostics and other fixture families still need
  review. Do not report F23 complete or approved from these counts.

## Completion criteria

There is one accepted source for each overlapping rule and one build
implementation of it. The numeric target decisions remain intact. Every
changed expectation has owner authorization, Rust and independent Lean
logic implement the same accepted rules, missing comparison coverage is
reported explicitly, and meaningful runtime/profile/performance checks
cover the integration. Record actual design/build PR links when they exist;
PR #46 currently names a design dependency, not a completed implementation.

## Decided-example audit

Baseline: `origin/main` at `9c54b96dbab7b0ed57ba05b4a04411ccd00df971`,
with the type decision branch at `9a87f81abc06f55dcb7408b441f2e839ec7e2d4d`.
The existing surface corpus has 251 decided files: 113 accept and 138 reject.
The exported core corpus has 190 files, of which 81 accept.

This is a static contract/semantic audit, not a run of the proposed checker.
Candidate source searches were inspected to separate runtime arithmetic from
logical expressions, imports, type bounds and already-proved operations.
Core JSON was traversed for runtime `Prim` operations, including function
bodies even when unused. Existing expectations and program files were not
changed. Counts measure files, not operators or independent language rules.

**14 accepted surface files lack the new arithmetic bounds.** Some have
actual overflowing inputs; two need stronger callee signatures despite
their shown bodies being safe. Existing modular checking uses those
signatures, not arbitrary inspection of the callee body.

| Existing accepted example | Why it needs migration |
|---|---|
| [fn-closure/move-closure-stored](../litmus/fn-closure/move-closure-stored.accept.prvb) | The closure adds unconstrained `u32` inputs `n` and `k`; `k = MAX`, `n = 1` overflows. |
| [fn-pointer/fn-pointer-table](../litmus/fn-pointer/fn-pointer-table.accept.prvb) | `inc` and `dbl` have no upper-bound preconditions; both bodies admit overflowing inputs. |
| [mod-prelude/prelude-name-hidden](../litmus/mod-prelude/prelude-name-hidden.accept.prvb) | `width * height` has no product bound; both fields are arbitrary `u32`. |
| [name-binding/module-and-member](../litmus/name-binding/module-and-member.accept.prvb) | Neither `one` signature promises its returned value. Their sum is not bounded by the contracts, even though both shown bodies return 1. |
| [name-binding/module-value-coexist](../litmus/name-binding/module-value-coexist.accept.prvb) | `flush` has no result contract; adding 7 cannot be proved safe from its signature, even though its shown body returns 0. |
| [name-binding/pattern-unique](../litmus/name-binding/pattern-unique.accept.prvb) | The tuple can contain `(u32::MAX, 1)`. |
| [ops-for/for-consume](../litmus/ops-for/for-consume.accept.prvb) | The sum has no bound on accumulated values. |
| [ops-for/for-lend](../litmus/ops-for/for-lend.accept.prvb) | The sum has no bound on accumulated values. |
| [ops-for/for-range-fact](../litmus/ops-for/for-range-fact.accept.prvb) | The index bound does not bound the sum of array elements. |
| [ops-using/using-in-loop](../litmus/ops-using/using-in-loop.accept.prvb) | A `u32` count has neither an upper-bound invariant nor an input-length bound. On a 64-bit target the number of matches may exceed `u32::MAX`. |
| [types-param/linear-elements-consumed](../litmus/types-param/linear-elements-consumed.accept.prvb) | The sum of redeemed ticket IDs has no bound. |
| [values-alias/alias-read-keeps-root-readable](../litmus/values-alias/alias-read-keeps-root-readable.accept.prvb) | Length bounds do not bound the sum of the three `u32` elements. |
| [values-alias/alias-root-after-block](../litmus/values-alias/alias-root-after-block.accept.prvb) | Setting `p.x` to 3 leaves `p.y` unrestricted; their sum can overflow. |
| [values-exclusive/alias-disjoint-fields](../litmus/values-exclusive/alias-disjoint-fields.accept.prvb) | `b + 1` has no upper bound on the borrowed `u32` field. |

**Two additional schematic examples need clarification:**

- [for-filter-captures-ref](../litmus/fn-closure/for-filter-captures-ref.accept.prvb)
  accumulates `u.score`, but omits the definition/invariants of `User`.
- [alias-per-iteration](../litmus/values-alias/alias-per-iteration.accept.prvb)
  increments `cell.count`, but omits the definition/invariants of `Cell`.

As written neither supplies a safety bound. If the omitted fields are
ordinary unbounded `u32` values, both also need migration, giving 16.
Do not report that conditional count as a checked exact verdict count.

Examples with usable bounds include the `n < 100` increment examples,
`j > 0` before `j - 1`, the `len >= 2` slice-end subtraction, the
`i + 4 <= len` byte loader and bounded loop increments. Literal arithmetic
and the signed minimum literal also stay distinct from an overflowing
operation. These observations do not claim that today's incomplete proof
pipeline can discharge every newly required proof automatically.

**25 accepted core files contain arithmetic that cannot satisfy the new
preconditions unchanged:** 22 include unconstrained `bump`, `double` or
`tick` bodies; three deliberately overflow. Several repeat common helper
declarations, so this is not 25 independent design cases. The core checks
all declared bodies, not merely the inputs used by each run annotation.

| Existing accepted core fixture | Cause |
|---|---|
| [a call through a function pointer](../litmus-core/a-call-through-a-function-pointer.accept.json) | Unbounded `bump`, `double` |
| [a fact about the version before a change](../litmus-core/a-fact-about-the-version-before-a-change.accept.json) | Unbounded `bump` |
| [a hold of &mut writes back at its release](../litmus-core/a-hold-of-mut-writes-back-at-its-release.accept.json) | Unbounded `bump`, `double` |
| [a hold that spans a loop](../litmus-core/a-hold-that-spans-a-loop.accept.json) | Unbounded `bump`, `double` |
| [a place held by & is read](../litmus-core/a-place-held-by-is-read.accept.json) | Unbounded `bump`, `double` |
| [a slice reads within its length](../litmus-core/a-slice-reads-within-its-length.accept.json) | Unbounded `bump`, `double` |
| [a static is read](../litmus-core/a-static-is-read.accept.json) | Unbounded `bump`, `double` |
| [a struct literal and a borrowed field](../litmus-core/a-struct-literal-and-a-borrowed-field.accept.json) | Unbounded `bump` |
| [a write through a hold of a part of a hold](../litmus-core/a-write-through-a-hold-of-a-part-of-a-hold.accept.json) | Unbounded `bump`, `double` |
| [an element exchanged by replace](../litmus-core/an-element-exchanged-by-replace.accept.json) | Unbounded `bump`, `double` |
| [an element read in bounds](../litmus-core/an-element-read-in-bounds.accept.json) | Unbounded `bump`, `double` |
| [an exchange leaves the other elements known](../litmus-core/an-exchange-leaves-the-other-elements-known.accept.json) | Unbounded `bump`, `double` |
| [an index known in bounds from a test](../litmus-core/an-index-known-in-bounds-from-a-test.accept.json) | Unbounded `bump`, `double` |
| [multiplication overflow aborts](../litmus-core/multiplication-overflow-aborts.accept.json) | Deliberate overflow/underflow |
| [overflow aborts](../litmus-core/overflow-aborts.accept.json) | Deliberate overflow/underflow |
| [subtraction underflow aborts](../litmus-core/subtraction-underflow-aborts.accept.json) | Deliberate overflow/underflow |
| [the caller learns a field's new value](../litmus-core/the-caller-learns-a-field-s-new-value.accept.json) | Unbounded `bump`, `double` |
| [the caller learns what &mut did](../litmus-core/the-caller-learns-what-mut-did.accept.json) | Unbounded `bump` |
| [the length of a range](../litmus-core/the-length-of-a-range.accept.json) | Unbounded `bump`, `double` |
| [the other fields are known after &mut of one](../litmus-core/the-other-fields-are-known-after-mut-of-one.accept.json) | Unbounded `bump`, `double` |
| [two elements at different literal indices passed by &mut](../litmus-core/two-elements-at-different-literal-indices-passed-by-mut.accept.json) | Unbounded `bump`, `double` |
| [two elements known to differ passed by &mut](../litmus-core/two-elements-known-to-differ-passed-by-mut.accept.json) | Unbounded `bump`, `double` |
| [two fields of one struct passed by &mut](../litmus-core/two-fields-of-one-struct-passed-by-mut.accept.json) | Unbounded `bump`, `double` |
| [write through &mut](../litmus-core/write-through-mut.accept.json) | Unbounded `bump` |
| [zero-sized call results retain effects](../litmus-core/zero-sized-call-results-retain-effects.accept.json) | Unbounded `tick` |

The three overflow/underflow fixtures should eventually be split into
proved-operation rejection cases and explicitly asserted-operation abort
cases, if the owner accepts the proposal. No expectation change is made now.

**Abort-authority migration is additional.** At least the two accepted
`ops-assert` files and `life-lend/using-lend-mut` need an `Abort` source or
changed assertion calls under the proposed signatures. Their arithmetic
is not the reason. Allocation and transitive library effects need a separate
audit once `Abort` provision and library signatures are decided. Rejected
examples may also gain unrelated arithmetic/permission diagnostics and must
be kept focused on their original rejection reason.

This audit excludes compiler UI fixtures, property generators, examples/
programs, inline spec snippets and multi-package fixtures. Those belong in
the implementation/design reconciliation inventory; the counts above are
not a repository-wide migration total.

## F23 audit of decided examples

Baseline: `origin/main` at `715732c2`, with 364 decided source examples
and 1,450 tracked Core cases. Each source candidate of the 2026-12-06
inventory was read by hand against the chapter 18 rules of RFC 0003 part
two. Core cases were traversed for runtime `Prim` arithmetic and for
`abort`. This is still a reading, not a run of the new checker. Classes:

- **Keep:** the verdict and reason stand as written.
- **Bound:** an accepted example needs a precondition, a result contract
  or a changed literal to prove its arithmetic; or a rejected example
  would gain a second, arithmetic error and needs the same change to stay
  rejected by its cited rule alone.
- **Abort:** the example calls `abort` or `assert` and needs `&Abort`
  (`ops.abort.authority`), so its `main` lists `Abort` (`fn.entry.roots`)
  and the permission is passed down.
- **Alloc:** the example allocates through a container or `Box` and needs
  `&A::Needs` at the call (`mem.alloc.heap`); under F16 `VecIn<a, T>` is
  spelled `Vec<a, T>`, and a `Vec<T>` user takes an allocator and ends the
  container by a call that takes it.
- **Globals:** the example acquires a `static mut` and needs `&Globals`
  (`static.mut.globals`).
- **Reason:** the verdict and code stand but the message changes.

No decided `main` has parameters or a `needs` block today, so
`fn.entry.roots` changes no example except by the roots the Abort, Alloc
and Globals examples now list.

### Source, accepted

| Class | Examples |
|---|---|
| Keep | conservative-extern/explicit-guard, nested-extern, plain-public, plain-struct, private-callback, publication, restricted-visibility, standalone-type; gen-impl/identity-matches; gen-instance/index-tied-to-logical-parameter; logic-facts/short-circuit-fact, negated-condition-no-break; logic-kept/kept-fact-in-while; mod-std/interface-for-primitive; name-binding/let-initializer-outer; ops-int/le-load, shift-by-u32; ops-precedence/arithmetic-groups; type-numeric/remainder-min, remainder-assignment, signed-division, signed-divisor, signed-shift, target-proof, target-type-identity, unsigned-negation; types-primitive/unfixed-number-is-i32; values-element/fact-about-old-version-kept, part-updates-whole; values-exclusive/two-mut-slice-elements; values-hold/nested-alias-writes-through; values-open/dependent-fields-reassigned |
| Bound | fn-closure/move-closure-stored, for-filter-captures-ref (`User` is undefined); fn-pointer/fn-pointer-table (a function pointer cannot carry a `needs` block, so the table's operations become `/ 2` and `% 3`); mod-prelude/prelude-name-hidden; name-binding/module-and-member, module-value-coexist, pattern-unique; type-numeric/arithmetic-copies; types-param/linear-elements-consumed; values-alias/alias-per-iteration (`Cell` is undefined), alias-read-keeps-root-readable, alias-root-after-block; values-exclusive/alias-disjoint-fields; ops-for/for-consume, for-lend, for-range-fact; ops-using/using-in-loop |
| Abort | ops-assert/assert-gives-fact, assert-is-ordinary-code; life-lend/using-lend-mut (also Bound; `*r` has no model) |
| Alloc | fn-accessor/accessor-write-updates-model; mem-cell/nested-ownership (spelling); mod-prelude/prelude-names-need-no-import; ops-for/for-consume, for-lend; ops-using/using-block-value; trust-conditional/conditional-result-perm (`aligned_alloc` needs `Heap`); types-logical/model-of-opaque-element; values-alias/alias-returned-final, alias-slice; values-exclusive/access-ends-with-expression; values-modes/modes-at-call-site; values-open/open-and-restore |
| Globals | static-mut/static-mut-acquire |

### Source, rejected

| Class | Examples |
|---|---|
| Keep | conservative-extern (all eleven rejects); fn-pointer/fn-pointer-contract; gen-* rejects; logic-kept/kept-fact-not-reassigned; mem-alloc/free-with-empty-block; mem-frac/write-with-half; ops-int/shift-by-usize, shift-on-bool; ops-split/divide-without-fact; static-mut/static-mut-no-permission; trust-abi/extern-fn-call-untrusted; type-numeric/cast-domain and the remainder and signed rejects; types-float/float-arithmetic-fact; types-primitive/unfixed-number-out-of-i32; values-element/fact-about-old-version |
| Bound | fn-closure/move-closure-captures-borrow; fn-pointer/fn-pointer-compare, fn-pointer-result-fact (also Abort); mod-method/method-outside-not-imported; mod-std/impl-on-primitive-outside-std; mod-use/import-keyword; ops-try/try-past-linear; values-open/nested-stale-field, stale-field |
| Abort | fn-pointer/fn-pointer-result-fact |
| Alloc | fn-accessor/accessor-no-yield-fact; mem-alloc/free-with-wrong-allocator; mem-cell/cell-freed-with-value-inside (spelling); mem-containers/container-not-released, deinit-nonempty; ops-for/for-lend-holds; types-param/linear-in-unmarked-param; trust-conditional/conditional-result-perm-unmatched; values-alias/alias-root-read-in-proof, alias-root-used; values-exclusive/two-mut-one-place, two-mut-vec-elements; values-open/open-at-end-of-borrow, states-differ-at-join |
| Globals | static-mut/static-mut-initial-value (also Abort), static-mut-not-released |
| Reason | ops-int/as-narrowing-fact: `as` is now proved, so the error stays P0312 but states the bound `x <= 255` |

### Core

The Core cases are exported from the model, so they change with the
model's export and are not edited by hand.

- **The shared `assert`.** 540 Core cases, 342 accepted and 198 rejected,
  declare the same `assert` whose `false` arm is a bare `abort`; only 6
  call it. Under `ops.abort.authority` that body is rejected. The general
  change is in the exporter: `assert` takes `&Abort`, and a case declares
  only the `std` items it uses. That second half is the per-package
  checking of `std` the owner chose on 2026-12-08.
- **Other `abort`s.** Accepted: explicit-abort,
  process-abort-does-not-consume-a-linear-logical-wrapper,
  process-abort-needs-no-token-field-loan-cleanup,
  a-selected-enum-arm-transfers-its-linear-payload,
  two-borrowed-enum-tag-reads-preserve-a-linear-payload and
  unreachable-statements-have-no-runtime-effect need `&Abort` from
  `main`. Rejected: eleven cases (seven in `main`, two in `check`, two in
  `foreign_identity`) would gain a second error.
- **Arithmetic, accepted.** 31 cases declare unbounded `bump`, `double` or
  `tick` (Bound; the same few helpers, so one change to the exporter's
  helpers). function-and-implementation-member-retain-distinct-declaration-identities
  adds two results with no contract (Bound). overflow-aborts,
  multiplication-overflow-aborts and subtraction-underflow-aborts overflow
  on purpose: each splits into a rejected proved operation and an accepted
  `add<Asserted>` that aborts. counting-loop,
  continue-to-an-outer-loop-from-an-inner-one, plain-values and
  division-by-a-difference-known-to-be-positive are Keep.
- **Arithmetic, rejected.** 38 cases declare the same unbounded helpers
  and would gain a second error; the helper change above covers them.
  a-float-is-not-an-integer-arithmetic-operand,
  arithmetic-on-bool-is-not-a-primitive,
  a-loop-keeps-a-fact-about-a-local-it-changes and
  division-by-a-difference-that-may-be-zero are Keep.

### Additions from the review of 2026-12-08

- Also Alloc, for one-argument `Vec<T>`: fn-closure/for-filter-captures-ref,
  ops-using/using-in-loop, values-alias/alias-read-keeps-root-readable.
  types-param/linear-elements-consumed is also Alloc for the `VecIn`
  spelling.
- Keep, as schematic: ops-using/using-early-return, using-enter-called,
  using-key-escapes, using-place-held, using-token-ended,
  token-borrowed-by-helper, token-hidden-in-struct, token-to-helper;
  fn-closure/closure-needs-kept, move-closure-called-twice. `Set` and
  `String` are not declared by the specification; these examples only
  take or return them and make no allocating call. When `std` declares
  them, they take an allocator identity as `Vec<a, T>` does.
- fn-contract/perm-ambiguous is retired by F6, not Keep.
- Package cases of accepted RFCs were outside this reading. RFC 0006's
  code-organization/report-abort, assert-evaluation, assert-library and
  assert-borrow use `abort!()` or `assert` without `Abort`, and
  assert-evaluation has an unbounded `n += 1u32`. How a test entry and
  `Termination::report` obtain `Abort` is an owner question.

### What acceptance changes

Source: 18 Bound, 3 Abort, 17 Alloc and 1 Globals accepted examples;
on the rejected side 9 Bound, 1 Abort, 14 Alloc, 2 Globals and 1 Reason, and 1 retired by F6. An example can be in more than one class.
Core: two exporter changes (the shared `assert` and the arithmetic
helpers), three overflow cases split, and the accepted `abort` cases
given `&Abort`. Each rewrite is proposed with the acceptance PR as an
expectation change, for the owner to approve file by file.

## Log

### 2026-12-01, owner, assurance arithmetic proposal during T13a

The owner supplied the Assurance/Asserted/Proved design, proposed extending
casts to `char` to `u32`, and raised pointer-to-integer casts without a firm
preference. Recorded the supplied design, a static accepted-example audit,
and the unresolved proof-family, abort-authority and compilation-mode
requirements. The full proposal is not accepted by this review. No
specification, model, compiler, library or decided example was changed.

### 2026-12-02, owner, deduplicate against PR 46

The owner pointed to the more exhaustive needs/gives proposal in PR #46,
expected a separate implementation and authorized deduplication. Reviewed
head `554dde7efbafcf9785174c9ab75a6334554be302`, its F1-F25 record, proposed
rules and relevant RFC sections. Replaced the duplicate live proposal with
an integration task, kept this filename, the arithmetic audit and the
existing log, and made RFC 0003 the home of overlapping decisions and build
work. The newer exemption-proposition design replaces the local associated
proof-family sketch. No RFC acceptance, PR mutation or implementation is
implied; foreground work remains recording-only.

### 2026-12-02, owner, T15 integration constraint

Cross-recorded the accepted truncating runtime/logical operator convention
and explicit Lean mapping so the contracts implementation preserves T15.
Euclidean wrapping helpers and the outstanding signed remainder edge case
remain visible in the integration requirements. No RFC 0003 policy change
or implementation is made here.

### 2026-12-02, owner, T16 integration constraint

Cross-recorded the accepted static precondition for runtime signed
remainder and the owner's clarification that logical `Int` has no fixed
bit size. Replaced the pending edge-case note with the accepted behavior
for the later contracts/core reconciliation. No implementation or change
to RFC 0003's assurance policy is made here.


### 2026-12-06, refreshed F23 candidate inventory

At main `06b8361a`, the tracked decided source corpus contains 364
examples. A lexer pass over their source identified 93 candidate files
across arithmetic, conversions, assertion and abort, allocation,
acquisition and entry. Thirteen source examples have parser errors,
including deliberately rejected syntax, and need separate classification.
The tracked Core corpus contains 1,024 JSON cases, 482 accepted and 542
rejected. Generated files outside that tracked set are excluded.

The pass also counts tokens in logical expressions and declaration syntax.
A candidate can retain its verdict as written, need an explicit proof or
authority, or already fail for a different reason. Before switching
operators, rerun against the checked proof and authority path, classify
these outcomes and preserve the reason of each unrelated rejection.

### 2026-12-08, F23 reading

Read each candidate of the 2026-12-06 inventory and the Core corpus at
`715732c2` and recorded the classes under "F23 audit of decided
examples". New since the 2026-12-02 audit: 540 Core cases carry one
shared `assert` with a bare `abort`, so the Core change is one change to
the exporter rather than one per case. The owner chose on 2026-12-08 to
finish this audit and a fresh review before RFC 0003 is accepted.

### 2026-12-28, checking generic Discard obligations for PR #933

The allocator migration above affects three examples attributed to
`types.param.discard`. [RFC 0049](../design/decisions/rfc-0049-accepted.md)
settles their class obligations. No program, verdict or error mark has
changed.

- [linear-in-unmarked-param](../litmus/types-param/linear-in-unmarked-param.reject.prvb)
  expects P0225 because the element parameter is unmarked. The current
  [Vec declaration](../std/vec.prvb) marks it `?Discard`. A linear
  `Ticket` is a valid element. By [the container rule](../spec/49-proposed-drop-contracts.md),
  `Vec<Ticket, Malloc>` then has no applicable destructor. A live vector
  must be dealt with even when its allocator is in scope. Rejection of
  this program cannot demonstrate the claimed bound error.
- [linear-elements-consumed](../litmus/types-param/linear-elements-consumed.accept.prvb)
  uses the older `VecIn` interface. It illustrates moving an element out
  and consuming it, independent of the current allocator interface.
- [linear-payload-not-dropped](../litmus/core-case-consume/linear-payload-not-dropped.reject.prvb)
  already fails at `Maybe<T>` as recorded in [M1-29](chapter13-migration-expectations.md).
  An unmarked enum parameter requires Discard. Giving the enum its own
  `?Discard` marker isolates the intended rejection in the body.

For a future migration, isolate the instantiation check with a local
`struct Wrap<T> { item: T }`. These signatures distinguish it without
allocating or abandoning a value.

```
fn bad(x: Wrap<Ticket>) -> Wrap<Ticket> { x }
fn ok(x: Wrap<u32>) -> Wrap<u32> { x }
```

With `struct Wrap<T: ?Discard> { item: T }`, both signatures are legal.
Changing the body to abandon `x` then distinguishes a linear payload
from a Discard payload. Recheck the diagnostic site separately when
the decided examples are migrated.
