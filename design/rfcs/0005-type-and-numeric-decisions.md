# RFC 0005: Type, expression and numeric decisions

- **Status:** accepted
- **Issue:** issues/type-checking-choices.md
- **Supersedes:** none

## Summary

Reconcile the owner's completed T1-T21 review, including T12a/T12b, with
the specification and boundary examples. The accepted
[decision record](../../issues/type-checking-choices.md) contains the full
choices and rationale. The owner accepted and requested recording each
choice; a fresh reconciliation review has been completed. It retains N4 method
visibility and the existing accessor/logical-result rules.

The language is for AI agents: source boilerplate is acceptable in exchange
for fast runtime, fast compilation and strong signature guarantees. The
record in AGENTS.md states these priorities without ranking them or granting
permission to infer new semantics from them.

This is specification work. New examples are paper semantic outcomes;
parsing and repository checks do not establish their type/proof verdicts.
The build remains [type-checking-reconciliation](../../issues/type-checking-reconciliation.md).
No compiler, Lean or standard-library implementation is in this PR.

## Motivation

Concrete boundaries now have one answer:

```proverb
struct Small { n: u32, small: @(n < 100) }
fn small() -> Small { Small { n: 7u32, small: _ } }
// Small { n: 7u32 } is missing a field; erasure does not supply it.

fn lexicographic() -> bool { (1u32, 100u32) < (2u32, 0u32) }

fn widen() -> (r: i16) gives(@(r === -1)) { i16::truncate(-1i8) }
fn rotate() -> (r: u8) gives(@(r === 129)) { 129u8.rotate_left(8u32) }
```

A split accessor supplies several second-class places under one parent
hold. A caller may update the disjoint views; the checker restores the
parent only after all views, nested holds and dependent invariants are
accounted for. Returning independent mutable fields of an invariant-bearing
struct is not justified by disjointness alone.

For numeric code, `usize` follows the selected target, while its logical
model remains unbounded. Signed logical and runtime `/` truncate alike;
right shift on a negative value still sign-extends. Signed wrapping and
truncation need a separate Euclidean remainder in their logical definitions.

## Design

| Decisions | Meaning |
|---|---|
| T1-T2 | Conditional aggregate comparisons, component equality and lexicographic order; fixed Option/Result variant precedence, checked tuple implementations at each used arity |
| T3 | Boolean total order, false before true |
| T4-T5 | Same-type pointer address equality and order without pointee bounds or permissions; neither implies logical identity |
| T6 | Every struct literal field explicit, including checked proof holes and owned permissions |
| T7 | Non-tail block statements need unit without a semicolon; explicit discard obeys linear/drop rules |
| T8 | Multiple accessor places, one parent hold, checked complete restoration and lexical tuple aliases |
| T9 | Whole-place replacement in a mutable-match arm only when its pattern binds no names; ordinary ownership still applies |
| T10 | Privacy-opaque user logical types qualify as indices; arguments stay variables or named constants |
| T11 | Arithmetic by value under Copy/move, comparisons by shared borrow |
| T12/T12a/T12b | Selected-target widths and proof assumptions, then concrete-width elaboration/emission while retaining source identities |
| T13-T14 | Integer cast domain plus existing char-to-u32 exception; no bare unsigned negation |
| T15-T16 | Truncating signed division/remainder in both layers; runtime remainder also proves exclusion of MIN/-1 |
| T17-T18 | No saturating shifts; retained methods check counts, not discarded bits; signed shifts use finite bits |
| T19 | Leading/trailing zero counts are total and return width on zero |
| T20 | Truncate takes the source mathematical value modulo destination width and decodes signedness |
| T21 | Rotations accept all u32 counts modulo width, including signed finite bit patterns |

The existing population-count and byte-conversion rules are made precise
using the same finite representation: counts range from zero to width,
bytes encode/decode two's complement, and native byte order belongs to the
target. No new public helper spelling or general conversion trait is
selected. Mathematical U_W/D_W notation in chapter 6 is descriptive.

The runtime address order is the target address order for that execution,
not a logical allocation-number order. Distinct zero-sized cells and
reused addresses retain different logical identities. A defined backend
lowering must implement that order even for unrelated allocations.

The core's existing hold binder may name a tuple place; component modes
come from the accessor signature. Tuple alias names project that one hold.
Release checks the entire restoration, and returning yielded places passes
the necessary dependent holds and retained obligations to the caller.
This description is not a claim that current one-result implementations
already verify accessor bodies.

Target proof checking happens for each selected target. Proof/cache reuse
requires valid assumptions, and downstream compilation cannot silently
retarget an artifact. A future Rust exporter emits concrete integers rather
than delegating usize/isize width back to Rust; no Rust backend is added.

## Rules

The table includes new/revised rules and existing accepted boundaries whose
coverage is added. Examples have the accepted outcome of this review.

| Rule | Examples |
|---|---|
| `core.check.accessor` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb` |
| `core.check.accessor-def` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/accessor-dependent-parent.reject.prvb`, `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.check.accessor.pass` | `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.check.release` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/accessor-dependent-parent.reject.prvb`, `litmus/type-numeric/nested-accessor.accept.prvb`, `litmus/type-numeric/nested-accessor.reject.prvb`, `litmus/type-numeric/accessor-replacement.accept.prvb`, `litmus/type-numeric/accessor-replacement.reject.prvb` |
| `core.syntax.statements` | `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.check.return` | `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.syntax.functions` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.syntax.places` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.syntax.types` | `litmus/type-numeric/target-type-identity.accept.prvb`, `litmus/type-numeric/target-type-identity.reject.prvb` |
| `elab.accessor-extent` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/nested-accessor.accept.prvb`, `litmus/type-numeric/nested-accessor.reject.prvb` |
| `elab.target-width` | `litmus/type-numeric/target-type-identity.accept.prvb`, `litmus/type-numeric/target-type-identity.reject.prvb`, `litmus/type-numeric/target-proof.accept.prvb`, `litmus/type-numeric/target-proof.reject.prvb` |
| `fn.accessor.one` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `fn.accessor.restore` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/accessor-dependent-parent.reject.prvb`, `litmus/type-numeric/nested-accessor.accept.prvb`, `litmus/type-numeric/nested-accessor.reject.prvb`, `litmus/type-numeric/accessor-replacement.accept.prvb`, `litmus/type-numeric/accessor-replacement.reject.prvb` |
| `fn.result.logical` | `litmus/type-numeric/logical-result.accept.prvb`, `litmus/type-numeric/logical-result.reject.prvb` |
| `gen.std.bool` | `litmus/type-numeric/bool-order.accept.prvb`, `litmus/type-numeric/bool-order.reject.prvb` |
| `gen.std.equality` | `litmus/type-numeric/aggregate-equality.accept.prvb`, `litmus/type-numeric/aggregate-equality.reject.prvb`, `litmus/type-numeric/optional-bound.accept.prvb`, `litmus/type-numeric/optional-bound.reject.prvb` |
| `gen.std.ordering` | `litmus/type-numeric/lexicographic.accept.prvb`, `litmus/type-numeric/lexicographic.reject.prvb`, `litmus/type-numeric/variant-order.accept.prvb`, `litmus/type-numeric/unreached-unordered.accept.prvb` |
| `gen.std.pointer` | `litmus/type-numeric/pointer-order.accept.prvb`, `litmus/type-numeric/pointer-order.reject.prvb`, `litmus/type-numeric/pointer-identity.accept.prvb`, `litmus/type-numeric/pointer-identity.reject.prvb` |
| `gen.std.tuple-impl` | `litmus/type-numeric/tuple-arity.accept.prvb`, `litmus/type-numeric/tuple-arity.reject.prvb` |
| `logic.ops.total` | `litmus/type-numeric/signed-division.accept.prvb`, `litmus/type-numeric/signed-division.reject.prvb`, `litmus/type-numeric/logical-division.accept.prvb`, `litmus/type-numeric/logical-division.reject.prvb`, `litmus/type-numeric/signed-wrapping.accept.prvb` |
| `mem.model` | `litmus/type-numeric/pointer-order.accept.prvb`, `litmus/type-numeric/pointer-order.reject.prvb`, `litmus/type-numeric/pointer-identity.accept.prvb`, `litmus/type-numeric/pointer-identity.reject.prvb` |
| `ops.int.bit-methods` | `litmus/type-numeric/zero-counts.accept.prvb`, `litmus/type-numeric/zero-counts.reject.prvb` |
| `ops.int.bits` | `litmus/type-numeric/signed-shift.accept.prvb`, `litmus/type-numeric/signed-shift.reject.prvb`, `litmus/type-numeric/right-shift-families.accept.prvb` |
| `ops.int.bytes` | `litmus/type-numeric/integer-bytes.accept.prvb`, `litmus/type-numeric/integer-bytes.reject.prvb`, `litmus/type-numeric/native-byte-roundtrip.accept.prvb` |
| `ops.int.convert` | `litmus/type-numeric/truncate.accept.prvb`, `litmus/type-numeric/truncate.reject.prvb`, `litmus/type-numeric/cast-domain.reject.prvb` |
| `ops.int.div` | `litmus/type-numeric/signed-division.accept.prvb`, `litmus/type-numeric/signed-division.reject.prvb`, `litmus/type-numeric/remainder-min.accept.prvb`, `litmus/type-numeric/remainder-min.reject.prvb`, `litmus/type-numeric/signed-divisor.accept.prvb`, `litmus/type-numeric/remainder-assignment.accept.prvb`, `litmus/type-numeric/remainder-assignment.reject.prvb` |
| `ops.int.neg` | `litmus/type-numeric/unsigned-negation.accept.prvb`, `litmus/type-numeric/unsigned-negation.reject.prvb` |
| `ops.int.rotate` | `litmus/type-numeric/rotate.accept.prvb`, `litmus/type-numeric/rotate.reject.prvb`, `litmus/type-numeric/rotation-max-count.accept.prvb` |
| `ops.int.shift-methods` | `litmus/type-numeric/shift-families.accept.prvb`, `litmus/type-numeric/shift-families.reject.prvb`, `litmus/type-numeric/checked-shifts.accept.prvb`, `litmus/type-numeric/right-shift-families.accept.prvb` |
| `ops.int.variants` | `litmus/type-numeric/no-saturating-shift.accept.prvb`, `litmus/type-numeric/no-saturating-shift.reject.prvb`, `litmus/type-numeric/signed-wrapping.accept.prvb`, `litmus/type-numeric/signed-wrapping.reject.prvb`, `litmus/type-numeric/no-saturating-right.reject.prvb` |
| `ops.split` | `litmus/type-numeric/remainder-min.accept.prvb`, `litmus/type-numeric/remainder-min.reject.prvb` |
| `ops.statement.result` | `litmus/type-numeric/statement-result.accept.prvb`, `litmus/type-numeric/statement-result.reject.prvb`, `litmus/type-numeric/statement-linear.accept.prvb`, `litmus/type-numeric/statement-linear.reject.prvb` |
| `types.param.logical` | `litmus-packages/type-numeric/opaque-user-index.accept.json`, `litmus-packages/type-numeric/opaque-user-index.reject.json` |
| `types.primitive` | `litmus/type-numeric/target-type-identity.accept.prvb`, `litmus/type-numeric/target-type-identity.reject.prvb` |
| `types.struct.literal` | `litmus/type-numeric/explicit-proof-field.accept.prvb`, `litmus/type-numeric/explicit-proof-field.reject.prvb`, `litmus/type-numeric/false-proof-hole.reject.prvb`, `litmus/type-numeric/logical-witness-field.accept.prvb`, `litmus/type-numeric/logical-witness-field.reject.prvb`, `litmus/type-numeric/permission-field.accept.prvb`, `litmus/type-numeric/permission-field.reject.prvb` |
| `types.target.proofs` | `litmus/type-numeric/target-type-identity.accept.prvb`, `litmus/type-numeric/target-type-identity.reject.prvb`, `litmus/type-numeric/target-proof.accept.prvb`, `litmus/type-numeric/target-proof.reject.prvb` |
| `values.alias.tuple` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb`, `litmus/type-numeric/nested-accessor.accept.prvb`, `litmus/type-numeric/nested-accessor.reject.prvb` |
| `values.match.assign` | `litmus/type-numeric/match-replace.accept.prvb`, `litmus/type-numeric/match-replace.reject.prvb` |
| `values.modes.operators` | `litmus/type-numeric/arithmetic-copies.accept.prvb` |
| `values.place` | `litmus/type-numeric/accessor-place.accept.prvb`, `litmus/type-numeric/accessor-place.reject.prvb` |
| `values.place.tuple` | `litmus/type-numeric/tuple-accessor.accept.prvb`, `litmus/type-numeric/tuple-accessor.reject.prvb` |

Rules have cited acceptance/rejection pairs except operand modes, explained
below; coverage of the full
behavior remains an implementation obligation, not a claim that one pair
exercises every clause. For total functions, the rejection is a
false result contract or a wrong argument type, not an invented invalid
integer input. Target selection additionally has the two-target validation
matrix in `litmus/type-numeric/README.md`; it is not mislabelled as a
single unconditional surface verdict.

## Interactions

| Area | Effect |
|---|---|
| Types and traits | Comparison bounds apply even to empty aggregates; explicit user impls remain necessary. No blanket impls, cross-type comparison, new arithmetic overloading or general conversion trait |
| Contracts, logic and proofs | Generated comparisons and restoration evidence are checked. Int is unbounded; signed division maps to explicit Lean Int.tdiv/Int.tmod definitions. Euclidean normalization is separate |
| Ownership and permissions | Every field explicit; no permission conjured by erasure. Tuple places preserve one parent obligation, dependent facts and lexical extents |
| Erasure and runtime behavior | Indices/holds/proofs erase. No runtime identity words, borrow flags or copy-to-join buffers. Arithmetic and bit-operation results remain as specified |
| Modules, compilation and caching | N4 visibility unchanged. Target facts belong to relevant cache/proof identities. Source primitive and resolved instance identity survive representation sharing |
| C interoperability | Fixed-width integers, justified ABI adaptations, defined unrelated-pointer order, no invalid signed shifts or MIN/-1 remainder |
| Diagnostics | Missing fields, bounds and ownership failures must describe the source obligation; a later core rejection is a compiler defect |
| Trust model and Lean model | No new trust. Existing target/backend duties are made explicit; exact logical definitions are checked, not axioms. Differential tests do not prove preservation |

Normalization and zero handling may require instructions on some targets.
This RFC does not promise universally zero-cost bit methods. Nonzero/range
facts may justify optimizing them; such optimization must be verified and
measured. It also promises no measured compiler speedup.

## Alternatives

The accepted record preserves each rejected alternative. They include
implicit proof-field insertion; rejecting multiple-place accessors;
nonlexical pattern aliases; fixed 64-bit usize; requiring all-target proofs
for every build; Euclidean source `/` and `%`; automatically correcting
runtime MIN%-1; saturating shifts; information-loss flags for checked
shifts; nonzero-only zero counts; zero-extending every signed truncate
source; and bounded-only rotation counts. None is silently reintroduced.

## Prior art

Rust supplies the aggregate ordering, Boolean order, count-based shift
families, total zero counts, sign-extending integer casts and rotations
used for comparison in the accepted record. Proverb retains its distinct
proof obligations, second-class places, linearity and cast policy.

- https://doc.rust-lang.org/std/primitive.u8.html
- https://doc.rust-lang.org/reference/expressions/operator-expr.html
- https://eel.is/c++draft/expr.mul
- https://llvm.org/docs/LangRef.html

The specification states Proverb rules without importing another language's
undefined behavior, panic policy or entire conversion surface.

## Unresolved questions

None of the reviewed T1-T21 choices remains open. This is not acceptance of
unrelated proposals or completion of their dependencies:

- PR #46/RFC 0003 owns assurance arithmetic, needs/gives and cast revision;
  PR #50 owns its build. Its latest owner log says the design is locked and
  the build authorized before formal acceptance. This RFC preserves the
  current checked arithmetic/cast baseline until the corresponding change
  lands, while carrying T16's independently accepted remainder requirement.
  Conversion pair declaration and generic-call mechanisms are coordinated
  there; T13a/T13b are not a second accepted implementation plan.
- PR #44's generic-core choices remain undecided. Do not substitute its
  proposed always-specialize behavior for T1's existing gen.compile policy.
  Aggregate checked implementations and general accessors depend on the
  necessary core and proof support; record concrete blockers during build.
- PR #35's accepted trust-marking and using-mut decisions are preserved.
  PR #45/RFC 0002 is merged as a proposal; try and broader cleanup choices
  belong to the next foreground group, not this RFC.
- PR #48's accepted spelling change and PR #51's landing are independent.
  This patch uses current main spellings; reconcile mechanical respellings
  against whichever lands first, without reopening the type decisions.
- The existing core-natural 64-bit limit must not narrow the accepted
  logical domain. Repair or coordinate it before claiming u64-bound proof
  support. The linear procedure's coefficient limit is a separate issue.

Implementation starts from the model, then independent Rust/Lean frontend
checks, elaboration/core/backend integration, std declarations and coverage.
Use meaningful negative controls and compare target widths, signed edges,
logical zero division, tuple/parent restoration and address identity. Run
required repository/model/Rust checks and before/after compiler benchmarks.
Report unsupported features, omitted comparisons and dependency blockers;
never turn a missing feature into a passed semantic test.

## Reconciliation review

A fresh review found that the old core function grammar could not express
component modes in a tuple accessor result. The grammar now distinguishes
an owned result from one or more borrowed result components, and release
and pass account for each mode under one parent hold. It also found wording
that could require an opened parent's invariant throughout access; the rule
now requires exclusivity throughout and invariant restoration before parent
access resumes. Coverage was extended from a nested alias to nested accessor
calls, to moved-out component replacement and retained remainder, and to
signed wrapping and all retained shift families.

The new surface pointer cases pin down comparison availability and forbid
identity substitution. They do not execute allocation reuse or compare
physical placement against logical allocation order; those need the memory
model/backend work. The target matrix and general permission-bearing
accessor restoration likewise remain build validation obligations.

The primitive arithmetic operands currently admitted are Copy, so a surface
example cannot distinguish moving a non-Copy numeric value from borrowing
it without inventing additional arithmetic overloading. The retained
arithmetic-copies acceptance checks ordinary Copy behavior only. The former
rejected Number operator example was removed from this draft because it
tested availability, not operand modes. The mode implementation must be
checked in elaboration and ordinary call/ownership tests; broader numeric
overloads remain outside T11.

The follow-up review confirmed the component-mode grammar and restoration
wording. It identified the old absence of a core place-return form; explicit
`return places` now yields accessor components without copying or moving
them, and return checking states the transferred-restoration exception.
The signed wrapping rejection now describes its deliberately false result
without attributing it to the wrong arithmetic formula. Neither review ran
semantic verdicts or proves source-to-core preservation.

## Validation

Repository checks cover rule identifiers, links, RFC traceability, package
fixture metadata and syntax. All 80 new source examples parse. The two
package fixtures add the opaque user-index boundary. Existing decided
expectations are unchanged. Semantic, model and backend validation remains
the separate build task; the surface examples are normative expected
outcomes, not a claim that the current compiler implements them.
