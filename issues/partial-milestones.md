# Partial construction and conversion

- **Kind:** task
- **Status:** open
- **Blocks:** general staged construction, heap cell conversion and vector spare capacity
- **Rules:** `values.drop.union`, `core.check.destruct`, `core.check.element`, `core.check.hold`, `mem.retype`

## Goal

Finish the staged construction work approved in RFCs 0075 through 0077.
Preserve private constructors, outstanding loans and all independent
linear and destruction obligations. The compiler must validate each
conversion. The caller cannot supply a representation witness.

## Checklist

### Structural conversion

- [ ] Resolve the privacy fixture in the design draft. The current
  parser rejects `pub(mod)` with P0010 before testing private access.
  Preserve the P0204 expectation for a client accessing a private
  field. The build tests use a child module to exercise this rule.
- [x] Check the standard slot, identity, fixed tuple and array cases and
  designated product companions in checked source.
- [x] Derive generic named products with nested companions in the same
  file, preserving type arguments and private fields. Test local aliases,
  public conversions across modules and the opaque leaf default.
- [x] Expand public companions for qualified fields from child module
  files. Verify nested generic products, missing writes and a private
  field after reloading the same package.
- [x] Support explicit child type imports, grouped renames and module
  aliases. Preserve the type arguments and the child’s visibility.
- [x] Select array and tuple conversions through local parameterized
  aliases, including shadowed and reordered type arguments.
- [x] Derive through local parameterized aliases of products, tuples
  and arrays. Follow explicit public re-exports and renamed imports.
  Keep glob imports rejected under `mod.use.glob`.
- [x] Check arrays of generic products and tuples with distinct
  instantiations of the same product. Preserve a sibling field after
  a take and write at one index.
- [x] Check nested generic products across package boundaries, including
  a renamed public re-export and privacy after a dependency edit.
- [x] Check associated equalities after substituting the call arguments.
  Require the selected implementation's bounds for both opaque leaves
  and designated generic products.
- [x] Provide checked Partible implementations for integers, bool
  and char. Reject an incorrect associated equality.
- [x] Check the f32 and f64 witnesses as opaque, width-specific
  snapshots. Check both a leaf and a derived product.
- [x] Exercise the relation through generic calls with only a Partible
  bound and no fixed associated equality.
- [x] Construct an empty companion with `T::uninit()` under a generic
  Partible bound. End and replace that value with linear payloads.
  Expose the empty tag across a call with a known one-slot representation.
- [x] Support the same constructor spelling for concrete opaque leaves
  and primitives. Check the associated representation before expansion.
- [x] Express fullness of a received abstract companion in a public
  contract without fixing its representation.
- [x] Compare release objects against direct scalar, record and array
  controls on LLVM and Cranelift with `perf/partial/forward.py`.
- [x] Compare open and finish separately for slots and products. Include
  generic specialization, a zero-length array and an eight-element array.
- [x] Compare a 128-byte array with its direct control, including
  the target and position of the native bulk copy.
- [x] Check an array finish after a loop against a direct control on
  LLVM and Cranelift. Retain separate storage on later mutation.
- [x] Compare opening and finishing a generic record array separately
  and together with direct controls on both native release backends.
- [x] Verify shared generic bodies and callers that
  cannot share a stack slot.
- [x] Remove redundant Cranelift stack traffic when an original array
  stays live across separate open and finish calls. Keep independent
  copies when the original is changed.

### Ownership and loans

- [x] Require a whole input to `open`, including method, free, nested
  and generic uses. Name the missing field in the diagnostic. Keep
  moves from intact siblings and conversion after restoration valid.
- [x] Construct, take, open and finish fixed non-Copy arrays without
  duplication. Run a linear swap on all three backends in both profiles.
- [x] Prove empty cleanup for fixed nested arrays and zero-sized slots.
  Reject loss of a live payload and an index move in a handwritten body.
- [x] Overwrite proved-empty fixed arrays, including nested arrays and
  a whole array behind an exclusive parameter. Reject a remaining live
  payload and a moved-out field at a whole-value drop.
- [x] Check generic call classes even when there is no dictionary.
  Reject implicit Discard for an unknown union tag when the payload
  may require destruction or consumption.
- [x] Check large repeated empty slot constructions and disposal using
  a quantified fact about the current snapshot. Reject a stale proof.
- [x] Prove disposal for nested slot arrays with symbolic lengths using
  the exact current snapshot at each dimension. Reject a different
  array, an incorrect inner bound and evidence invalidated by a write.
- [x] Extend recursive empty disposal to dependent generic products.
  Retain all independent destruction and linear obligations.
- [x] Support same-mode loans through full slots, records, tuples
  and arrays. Restore the final payload and retain the identity of
  every slot. Reject holes, aliasing and a mismatched loan mode.
- [x] Use individual full element facts in a derived array field
  or a literal to prove a quantified loan for small concrete lengths.
  Keep unbounded and symbolic lengths on the quantified path.
- [x] Borrow an abstract companion through a Partible bound. Preserve a
  linear payload and prove that replacing it supersedes the old value.
- [x] Extend same-mode loans to slices. Prove the final length, all full
  tags and the exact updated payload for a dynamic index on a slice
  parameter. Support reads of concrete subranges with a nonzero start.
- [x] Recover parent reads and takes after a mutable subrange loan.
  Check the exact updated slot and untouched slots on both sides.
- [x] Prove the exact value of an untouched element inside the borrowed
  interval. Retain the distinction between slot snapshots and models.
- [x] Forward a private field accessor through its borrowed argument
  on Cranelift. Keep effects and independent compilation boundaries.
- [x] Eliminate extra Cranelift stack traffic on projected reads and
  writes through full aggregate loans.

### Generic filling

- [x] Carry const usize lengths through Chapter 13 checking and erasure.
  Exercise forwarding, aliases, records, repetition, array length and
  length terms in contracts and runtime expressions.
- [x] Convert a full array of slots at symbolic capacity and recover
  each exact payload. Test empty, incorrect and stale proofs and compare
  isolated open, finish and round trips against direct array moves.
- [x] Prove reads at a written index and preservation at a distinct
  index. Check counterexamples with insufficient bounds or separation.
- [x] Check an in-place push with a quantified full prefix and empty
  suffix, including the previously vacuous prefix at construction.
- [x] Check repeated calls at literal capacities 0, 1, 2, 4, 8 and
  16. Reject early completion and a write past capacity. Preserve the
  effects of the operand of a zero-length repeat on all backends.
- [x] Prove a loop carries the initialized prefix and empty suffix.
  Reject missing and repeated writes and invalid subscript bounds.
- [x] Check a Copy builder with only the prefix and length bound.
  Reject a missing store and a call to write without proof of emptiness.
- [x] Keep dependent proof fields in a record snapshot. Prove a
  postcondition over the returned record, use the stored evidence
  on entry and reject a stale write through a field or a mutable call.
- [x] Move the prefix, empty suffix and length bound into a fixed
  Copy builder. Exercise a loop on the native release backends, reject a
  nonempty initial suffix and check zero-capacity completion.
- [x] Accept a quantified builder with a non-Copy payload, including
  a linear ticket. Reject mismatched initial tags, early completion
  and an unconsumed payload.
- [x] Move a two-element builder with stored proofs through generic
  calls, preserving the payload order and consumption obligations.
- [x] Check an in-place loop with linear tickets and an explicit
  capacity bound in the prefix. Reject a push past capacity and a
  second take from the same slot.
- [x] Check the linear loop with only `j < len` in the prefix.
  Check the stored-proof variant without local proof bindings.
- [x] Repair individual proof fields after adjacent dependent writes.
  Recheck preserved and replacement evidence before the next whole use.
- [x] Check the final slot tag and exact linear payload after a repair
  through a mutable record parameter.
- [x] Repair across straight-line local computations and preserve the
  enclosing record's own linear or destruction obligation. Reject a
  stale proof, a whole read while open and missing consumption.
- [x] Handle repairs across branches and borrowed bindings where the
  ordinary join and loan rules allow them.
- [x] Check a single in-place Filling implementation with a quantified
  full prefix and empty suffix across lengths, including zero.
- [x] Give push a checked contract preserving all earlier payloads
  so callers can prove an entire sequence across successive pushes.
- [x] Consume a generic array in order in a checked example with a
  function pointer. Include zero length and reject a duplicate take.
- [x] Preserve a logical model before consuming the source and
  specialize a quantified payload equation through a take. Check
  independent saved models, stale writes, and out-of-bounds indices.
- [x] Prove a map's input-output relation for a step with its own
  contract and expose the checked library operation.

### Storage, vectors and measurements

- [x] Prove the heap charter laws and prove that splitting and joining
  halves, writing, taking, opening and finishing a single cell are
  permitted ledger steps. Require matching observations across shares.
- [x] Check explicit parameters of concrete indexed permission records.
  Keep a slot snapshot in state and a deed in a separate owned field.
  Preserve the final state through a mutable call. Reject mismatched
  indices and missing authority.
- [x] Instantiate storage records without conflating the identities
  of payload types with equal snapshot representations.
- [x] Pack, unpack and forward a generic permission record through
  checked erased helpers while preserving the state-dependent deed.
- [x] Check pointer copies and separate cell identity from address
  equality even for two pointers known to have the same address.
- [x] Expose pointer placement in contracts and permission indices.
  Keep the logical address and cell keys opaque and distinct.
- [x] Transfer a nested permission and its dependent state, rejecting
  an attempt to discard an inner linear permission at the declaration.
- [x] Pass pointers through generic logical helpers and permission steps
  with the correct snapshot type for each target.
- [x] Carry a proof of an inner permission's current state in a wrapper.
  Check it when packing and recover it on consuming the wrapper.
- [x] Distinguish the exact stored payload from evidence of the full tag.
  Reject a change of cell even when the address stays fixed.
- [x] Elaborate the Chapter 9 short form using the same pointer for
  both the hidden identity and address. Retain the explicit form.
- [ ] Preserve the implicit cell index in each checked memory operation.
  A standalone address is insufficient evidence of the cell identity.
- [x] Interpret whole and half shares exactly. Tie the ledger to one
  asset across allocation origins and distinguish share changes.
- [x] Check a record snapshot equality at the declared indices and verify
  the agreement law on the two actual borrowed values.
- [x] Require checked agreement for shared indexed record parameters
  in runtime contracts. Select on payload types and the substituted
  index terms, reserving explicit exclusive arguments first.
- [x] Check explicit share arguments and indexed record contracts in
  erased steps. Track owned, shared and exclusive entries across calls.
- [x] Pass owned records across runtime calls, returns, ordinary
  conditional joins and loop heads and exits. Check every transfer.
- [x] Support named and positional record arguments and results at calls.
  Preserve the exact type when a returned permission gets a name.
- [x] Invoke erased permission steps in runtime functions and check
  their effect on later runtime calls. Verify the steps erase.
- [x] Lend the primitive deed stored in a live permission record for
  validation. Keep the loan on the parent until the call returns.
- [x] Move an indexed permission into an owned runtime struct, borrow
  its field and take it back out at its sibling's value. Check local
  renamings, generic and concrete owners, mismatched identities,
  overlapping loans and writes that would leave a stale index.
- [x] Include nested permission state in the parent snapshot. Recover
  the exact equation when opening without duplicating the authority.
- [x] Pass a shared child permission to checked runtime and erased
  calls. Preserve the exact saved state through the return proof.
- [x] Prove storage agreement for two possibly aliased borrows in
  the heap model without assuming joint ownership of two fractions.
- [x] Project proofs about the state of a borrowed record, including
  nested full and empty slot evidence. Accept matching explicit and
  inferred proofs. Reject a sibling's evidence in both call modes.
- [x] Carry the exact charter witness through generic storage records.
  Check both directions of a share transfer, pair validation and the
  frame condition for an exclusive change of observation.
- [x] Check the private live and vacant wrappers over a generic deed,
  including a full outer cell with an empty inner slot, opening and
  repackaging, and payload agreement through splitting and joining.
- [x] Seal the single-cell heap deed and check the two private
  accessors against Storage. Verify generic write and take with exact
  snapshots and exercise the actual pointer on all three backends.
- [x] Check shared and exclusive payload access through the borrowed
  slot, including forwarding a loan through a copied pointer.
- [x] Seal the range deed and check the private shared and mutable
  slice accessors. Prove restoration of the ordered state without
  changing any identity outside the range.
- [x] Return slice descriptors by value and preserve target-width
  lengths. Test nonzero offsets and zero-sized elements at large
  indices on C, LLVM and Cranelift.
- [x] Connect the ordered snapshot list to the borrowed slice at
  each index. Check generic writes, reads and takes with exact
  payloads and test the resulting code at a nonzero offset.
- [x] Carry a private, full-share storage record through `Uninit`
  and `PointsTo`. Prove agreement for the empty cell, check an
  explicit live read and take, and exercise write then take with
  the returned payload and empty permission.
- [x] Require the exact ordered list of empty slots for
  `UninitRange`, check its agreement, and reject a wrong length,
  shifted interval, different origin and fractional ownership.
- [x] Use the empty-range proof for a write at a dynamic index and
  the private full-range description for an exact shared read.
  Check lookup through immutable local literals as well as direct endpoints.
- [x] Lend the entire initialized slice from the private range record.
  Prove the exact payload at every index. From exclusive storage and
  full tags, prove exact restoration after a mutable slice loan.
- [ ] Restore the outer range record after an exclusive loan and
  expose the representation of range contents after [T7](logical-twins.md).
- [ ] Connect the [heap agreement proof](heap-deed-agreement.md)
  to implicit live permissions after the owner decision.
- [ ] Connect these steps to source permissions and checked storage
  accessors under RFC 0076. Test init, take and retyping under
  exclusive ownership, including failure with an outstanding share.
- [x] Prove the ledger update for opening and finishing full ranges,
  including zero stride. Prove that restoring the spare slice updates
  only that region and that committing a ready prefix preserves
  the stake for the whole block.
- [x] Prove the ordered partition of the heap stake and its inverse
  for arbitrary starting indices and strides. Check private range
  records, their lengths and both transfers in source.
- [x] Prove the heap transitions for removing the first and last
  cells, using the exact one-element stake at either end.
- [x] Separate the exclusive spare range into an ordered, full prefix
  and an all-empty suffix, and extend the existing live prefix.
- [x] Model a linear allocator block with a charter per allocator.
  Prove allocation, return, uniqueness at the base address and
  preservation of the exact block over commit, including stride zero.
- [x] Thread the same allocator block and live prefix through private
  reservation, release of the spare range, restoration and commit.
  Preserve both the cell interval and the exact payload order.
- [x] Check the private one-layer cell ledger conversion in both
  directions. Require the full share and the exact nested payload.
- [x] Recover named proof fields from nested permission records in
  runtime functions and erased steps. Reject a sibling's evidence.
- [ ] Preserve identities, exact snapshots, cleanup and allocator
  obligations across range operations and erased cell conversions.
- [x] Move a real exclusive vacant interval into a private runtime
  owner, lend its slot slice and verify an indexed write through it.
- [x] Recover the same vacant interval on a no-write abort. Reject
  another owner's evidence and a changed endpoint.
- [x] Seal a private committed interval with the exact count and
  original storage. Check the bound, full prefix and empty suffix.
- [ ] Connect the returned interval to the old live prefix and allocator
  block in the runtime vector. Exercise reads, partial success, cleanup,
  moved-out callers and zero-sized elements through that API.
- [ ] Implement RFC 0077 with ordered commit, correct cleanup and
  allocator obligations.
- [ ] Compare release benchmarks and compile times at each milestone.
  Record backend differences and investigate regressions.
- [ ] Run model, compiler, diagnostic, differential and repository checks.
  Publish the evidence in the stacked pull requests.

The separate [assignment decision](slot-assignment.md) does not block
implementation. The lending accessors belong to a separate effort.

## Log

### 2026-12-13, PR #233

Started tracking the implementation against the accepted design and
the direct release controls. Keep an item open until it has positive and
negative coverage appropriate to the rule.

The native [release checks](../perf/partial/forward.py) compare ten
programs with matched direct controls in both LLVM and Cranelift. The
[quantified builder](../perf/partial/quantified.prvb) still fixes its
capacity in the source. Investigate repeated pushes and nested cleanup
as separate compile-time workloads.

The [two-push probe](../perf/partial/README.md#quantified-construction)
takes 21.20 seconds with a warm release compiler, including 20.91 seconds
inside Chapter 13. Investigate repeated instantiation and comparison of
quantified premises at call sites. Keep this distinct from the
[two-input runtime measurement](../perf/runtime/SLOTS.md#after-native-conversion-forwarding),
which exercises the existing fixed-step builder.


### 2026-12-13, quantified call sites

The [repeated call measurements](../perf/partial/README.md#repeated-calls-on-quantified-prefixes)
compare the same caller before and after 89015078. Two pushes and
completion fell from 26.351 to 1.428 median CPU seconds. Sixteen pushes
now verify in 5.515 median CPU seconds. Each capacity still instantiates
a distinct source program with a literal length. Const lengths remain
open.

The [runtime comparison](../perf/runtime/SLOTS.md#quantified-pushes)
checks the same inputs and result for both builders and direct
arithmetic. LLVM emitted identical code. Cranelift eliminated the branch
in the quantified version but retained the calls and stack traffic.


### 2026-12-13, qualified child products

A child file makes public field paths available after configuration
selection. The parent derives against those paths and still calls the
checked methods of the child. The driver test for
`Packet<T> { pair: owner::Pair<T>, z: u32 }` writes individual nested
fields, finishes, opens, replaces one field, then finishes again. The
result is 20 on both native release backends. The same program fails
when a write is missing or a child field becomes private. An import
alias, a re-export or a separate package still needs resolved metadata.

### 2026-12-13, release code for scalar writes

Both native backends passed all 11 byte comparisons, including a
128-byte array. In the larger case the direct Cranelift control and the
round trip have the same bulk copy. The [paired runtime runs](../perf/runtime/SLOTS.md#scalar-write-helpers)
show fewer helper calls and an 18.6% drop in the median time of the
quantified Cranelift builder. The remaining constructor, push and
completion calls still cost time.


### 2026-12-13, loop invariants and storage reuse

The [loop example](../perf/partial/prefix-loop.prvb) carries three proof
bindings. Its index starts at zero and stays within capacity. The slots
below it are full and the slots from it to capacity are empty. The loop
proves all three facts again after a write and an increment. Completing
the array and reading two positions returns 31 on all three backends.

A quantified proof field can describe an array of empty slots. An
unbounded subscript or an incorrect slot tag fails. An ordinary builder
still needs a way to restore both dependent proof fields together after
updating its storage and cursor. The loop checks don't require that
mechanism. They also don't replace the per-element expansion of finish
or the outstanding const-length work.

### 2026-12-13, sequential construction

The [loop and proof measurements](../perf/partial/README.md#checking-one-loop-body)
separate the cost of each call site from keeping a second range
invariant. At capacity 32 with completion, one loop took 2.01 seconds
in Chapter 13, compared with 12.09 for written-out calls. The
[Copy builder](../perf/partial/copy-prefix.prvb) relies on ordinary
assignment to replace the next slot. Both native release builds return
31. The weaker invariant says nothing about the remaining slots. Keep
the strong contract for writes that require empty storage.

### 2026-12-13, proof fields and constructor results

Carrying the prefix in a proof field needs ordinary field projections
in contracts to work on records with proofs. This smaller example
reported P0312 at 62f17d37.

```proverb
pub struct Bounded { len: usize, full: @(len <= 4usize) }
pub fn new() -> (b: Bounded) gives(@(b.len === 0usize)) {
    Bounded { len: 0, full: _ }
}
```

Removing the proof field and its initializer makes the postcondition
check. Keeping the field and changing the return to `-> Bounded`
without the postcondition also checks, and changing the length to 5
then fails. This is separate from restoring fields after mutation.
Keep the proof in the snapshot as required by `types.logical.snapshot`.


### 2026-12-13, proofs carried by the builder

A dependent field now contributes a predicate over the preceding data
to the snapshot. The Lean model and compiler construct a dependent
pair at the universe of the proposition. The checked proof stays in
the snapshot and erases from the executable. Proof search projects
the evidence from the same version of the builder as the array. An
unrelated local named `len` cannot acquire the builder's bound.

The two implementations of the whole write rule used to report no
dependencies for every field. The following update was accepted with
no postcondition. A later call could receive a value whose proof no
longer described its data.

```proverb
pub struct Bounded { len: usize, full: @(len <= 4usize) }
pub fn invalidate(b: &mut Bounded) { b.len = 5; }
```

Chapter 13 now enforces [the existing rule for dependent writes](core-mut-borrow-of-field.md).
Use whole replacement to supply a proof at the new values. A write
to an independent sibling still works. Separate updates that open the
record and later repair its proofs remain on the checklist.


The [prefix-only version](../perf/partial/stored-prefix.prvb) and
[version with all three proofs](../perf/partial/stored-invariants.prvb)
both returned 31 on LLVM and Cranelift in release mode. Only the second
can call `write` from the cursor bound alone. It needs no proof binding
at the loop head. Both use Copy data, a literal length and a local array
during push. General lengths and non-Copy construction remain separate
steps.

### 2026-12-13, imported child products

The nested packet also works with `use owner::Pair`, `use owner as child`
and `use owner::{Pair as Coords}`. The same use-tree traversal supplies
the spelling during expansion and the path during name resolution.
The owner still controls which companions it exposes. The renamed
packet returned 20 on LLVM and Cranelift in release mode. Both the
qualified and renamed versions reject a missing write and reject field
access after a public field is made private.

### 2026-12-13, aliases of arrays and tuples

Array and tuple conversions now follow local type aliases with explicit
type arguments. Each nested application binds parameters in its own scope.
The ordinary type checker still checks the two resolved types, including
each payload and array length. The simple array and the mixed tuple
returned 9 and 20 respectively on LLVM and Cranelift in release mode.

Taking a nested element without filling the hole exposed a stack overflow
during proof search. Reading a model back from the kernel can introduce
fresh projections. Reducing their arguments again can expand without
bound. Only descend into strict subterms of the input. The missing write
now fails at completion with P0312. Replacing the payload succeeds.

### 2026-12-13, linear builders

Independent empty constructors give an explicit list of snapshots.
Prove a read at a symbolic position using the repeated-list lemma only
when every snapshot is the same and the list ends at nil. The kernel
checks the equality with the actual list. There is no new Copy evidence
or exception to the obligations on the tickets.

The in-place quantified builder with a generic caller returned 31 on
C, Cranelift and LLVM in both profiles. The [builder carrying all three
proofs](../perf/partial/linear-pair.prvb) returned 31 on both native
release backends. It moves the receiver out, takes its data, updates it
and puts the whole value back. Moving only the data and then assigning
to the still open receiver currently produces P0900. A second use of
a moved generic argument also gets this fallback diagnostic. Both
programs are rejected. Further work on open receivers and source
diagnostics is needed.

### 2026-12-13, concrete record payloads

A generic call with a concrete record can substitute the record's
snapshot type into a scalar type parameter. Reconstruct the field
models from that shape in both the Lean and Rust checkers. Previously
a postcondition about the exact ticket made the logical context ill
typed. Even a subsequent proof about the cursor then failed. The
original call with its full postcondition now succeeds twice and the
ordered result is 31 on both native release backends. The model checks
the matching constructor equation and rejects a different payload type.

A separate loop experiment with a concrete linear record and explicit
caller-maintained facts still fails to reestablish the quantified full
prefix after push. Keep this case separate from the straight-line calls
and from the builder with stored proofs.

### 2026-12-13, quantified linear loop

The [in-place loop](../perf/partial/linear-loop.prvb) checks with the
explicit bound `j < len && j < 2` throughout. Changing only the caller
or only the postcondition was insufficient. Both native release builds
returned 12. The tests exercise the two different mistakes of an extra
iteration and a second take from an already empty slot.

### 2026-12-13, a prefix stated once

The shorter prefix already worked for `u32`. Both a Copy record and a
linear one failed. Proof search filtered out a quantified postcondition
before trying to prove the index bound. The tag test on a generic slot
and its concrete instantiation used different syntax for the same
payload type. Compare the binder domains by kernel conversion when
the tag bodies agree. The checker still tests the full predicate at
the selected index. The loop now works with just `j < len` in the
prefix. A wrong write index, a second take, an out-of-bounds read and
an extra iteration are rejected. The [caller with stored proofs](../perf/partial/README.md#building-with-linear-payloads)
also ran on both native release backends.

### 2026-12-14, generic fields and cleanup

Derivation and aggregate calls now share alias substitution. The generated
companion uses the associated type of a re-exported child, so the facade
can keep its defining module private. The actual field declarations and
resolved type arguments still go through the closed representation
check. The compiler rejects glob imports under RFC 0050.

After a write to `p[0].x`, a read of `p[0].y` needs the value of that
field before the write. Search now follows the sibling projection through
the indexed update. The proof transports the entire goal, and the kernel
checks it. Omitting the write back to `x` blocks completion.

A whole array overwritten through an exclusive parameter moves into an
owned temporary for decomposition. After cleanup, Core checks `clear`
before reusing the place. A moved-out field is not an empty slot. Whole
replacement with a field still moved out and implicit destruction of an
open value with a destructor now report P0304. For the builder with
stored proofs, move the old value out before rebuilding it as in
[the linear pair](../perf/partial/linear-pair.prvb).

### 2026-12-14, generic calls and cleanup

A call to a generic function that fixes the associated type can now use
a generic product or an opaque leaf. Resolve the projection after
substitution, then check the implementation and all its bounds. The
tests change the associated type argument, supply the wrong shape, and
leave out an implementation's Copy requirement. A plain `T: Partible`
alone still needs a checked conversion through an abstract representation.

The Chapter 13 call rule also checks Copy and Discard independently
of trait selection. Even if a caller can prove a particular slot empty,
it cannot supply a function that may drop any slot of that type with a
Discard dictionary. A payload with a destructor can be passed directly
to that function. Wrapping that payload in an untagged union prevents
the same call, including through arrays and tuples.

### 2026-12-14, package boundaries and array disposal

A client can derive a companion for a record containing a public
dependency's generic product. The driver test builds the direct version
and checks it again through a renamed public re-export. Omitting the
second write or making the second field private causes rejection.

A million empty slots can be constructed and ended without a million
moves. Both checkers also accept a bound of 2,048 with a proof of
emptiness at every index. A different array, a bound of 2,047 or a
proof of Full fails. The source test also changes the array after the
proof. The original proof cannot justify ending the new value. This
does not supply a Discard dictionary or prove arbitrary nested updates.

[The release controls](../perf/partial/README.md#conversion-instructions)
cover 19 pairs per backend. Specializing a generic opening, finishing
or both under an associated equality matches the corresponding direct
consumer on LLVM and Cranelift. A separate unused array of 2,048
empty slots has no initialization loop on either backend. Cranelift
still reserves stack space for that array. LLVM removes the allocation.

### 2026-12-14, dependent proof repair

The [linear builder](../perf/partial/repaired-linear.prvb) updates the
slot and the cursor of a borrowed value, then assigns its three proof
fields. It returns 12 on LLVM, Cranelift and C in release mode. Each
assignment is checked against the new data. Changing an unmentioned
proof's subject fails with P0313. Leaving that subject alone keeps the
old evidence usable. A false replacement goal fails with P0312.

This path uses the existing open, construct and clear rules. It
supports adjacent writes on a local or parameter followed by explicit
proof assignments. The source has no whole-record replacement. The
compiler still introduces a temporary, and neither a constant-time
push nor general const lengths follow from this test.

### 2026-12-13, const usize lengths

The driver test `partial_values_const_lengths_preserve_layout_and_ownership`
passes a const parameter through a second generic, a record, a type
alias and a return contract. The first three examples return 17, 4
and 2 on LLVM, Cranelift and C. The first counts an effect in the
operand of a zero-length repeat. The second creates and ends empty
slots for a linear payload at capacities 0, 2 and 2,048. The third
compares the result of an array length query with a const expression
in a contract. A fourth proves that `i < N` suffices for `i + 1` to fit,
while `i <= N` alone is insufficient. It returns 2 on all three backends.
The type comparison covered 888 programs and 45,237 types on each of
the 32-bit and 64-bit targets with zero disagreements. Erasure matched
the reference in 446 programs under three specialization policies.

Const arguments are checked against the target's usize range. The
compiler specializes functions with length parameters and carries no
extra runtime argument for the capacity. Existing layout limits still
apply to materialized arrays. This covers literals and const usize
binders. It does not add arbitrary const arithmetic in types. Generic
conversion, construction with a cursor and the native cost checks are
tracked separately above.


A single array of standard slots now opens and finishes at symbolic
capacity. The kernel records both the tag and the exact payload at every
index and checks the full prefix against the current snapshot. Opening
and finishing each prove the source-level element relation. The new
driver test covers zero length, two linear tickets, and a 2,048-element
edit. All three release backends returned 12. Missing evidence, a stale
snapshot, another array's payload, unequal lengths and a lookalike
union fail. The Lean exporter supplies both a positive round trip and a
rejection for using the payload equation as a tag proof.

The [object comparison](../perf/partial/forward.py) now checks 22
control pairs per native backend. The new functions convert an array at
symbolic length and specialize at two elements. These comparisons cover
specialized code and leave shared generic bodies on the checklist.

### 2026-12-13, public sequential builder

[The standard builder](../std/partial/partial.prvb) now checks one body
for all capacities. The [release example](../perf/partial/generic-filling.prvb)
returned 12 on LLVM, Cranelift and C. It instantiates the same loop at
0 and 2,048 and consumes two linear tickets in order. Checking the whole
example with a development compiler and a warm sysroot spent 151.72 s of
152.21 s in Chapter 13 on the C run. Code generation and the C compiler
together took under 50 ms. The much smaller [single-push check](../perf/partial/grow.py)
also follows the calls in the exported object. Neither native backend
emitted a bulk copy or fill in this probe.

The stored facts establish occupancy. Push specifies the written value
and complete relates every output element to its slot on entry. A
separate proof that every earlier payload survives a push exceeded the
memory budget in an initial experiment. The runtime ordering check
does not establish that postcondition.

### 2026-12-13, in-place proof fields

Core now checks the installation of pure proof terms and packing in one
step. It keeps the existing runtime fields and rechecks untouched fields
at the current sibling values. The original record retains its own linear
or destruction obligation. This implements `core.check.construct` and
`core.check.pack` without a temporary or a new trusted operation.

Five new Lean cases cover fresh, stale, missing, duplicate and runtime
field updates. The compiler agreed with the model on all 794 programs.
The linear, destructor and intervening computation probes returned 3,
12 and 7 on LLVM, Cranelift and C. Losing a required ticket or the
enclosing obligation fails with P0311. A whole read during the repair
fails with P0313. All 44 isolated release comparisons still matched.
The [two-push timing](../perf/runtime/SLOTS.md#public-sequential-builder)
shows an overhead on Cranelift for the complete API.

### 2026-12-13, preserving values across pushes

The standard builder now proves the frame condition that exceeded
the memory budget in the first experiment. A private indexed store
establishes the pointwise postcondition before the cursor changes.
Search specializes the frame at a read index, transports a read over
equal indices with its bounds proof, and projects equal constructor
fields. It uses ordinary kernel proofs about models. This cannot
justify a read without the required tag.

Callers can prove the first and middle values after three pushes and
the first returned element after completing a pair. The wrong index
or a read from a different builder fails with P0312. Taking an owned
result into a local can also start a repair. Omitting the replacement
write when a full field is required fails with P0312.

[The consuming map](../perf/partial/consuming-map.prvb) returned 12
on LLVM, Cranelift and C. The negative control takes a ticket twice.
Its rejection at the second take tests that the proof tracks the
new storage state. The step's type alone cannot state which output
it produces. Keeping the original input for a stronger proof needs a
logical binding before the move.

[The storage check](../perf/partial/README.md#preserving-earlier-values)
still shows one large buffer on Cranelift and a direct return on LLVM.
The helper added 32 bytes to the Cranelift text section including unreachable
code. It adds no call to the reachable push path. The public benchmark
still pays for the push and complete calls on Cranelift.

### 2026-12-13, preserving the model of an owned input

`let before = model!(values);` in a runtime function saves a logical
value before the array moves. For an immutable saved array the checker
keeps a private logical snapshot behind the list model. A subscript
still needs an in-bounds proof. No caller can use the model to recover
ownership or prove an active tag.

The indexed read proof now handles bounded payload equations, including
a chain through a second array when the contract states elementwise
equality. A shorter interval that excludes the read index fails. An
empty interval supports a claim about its payloads only when a proof of
contradiction rules out every index in the interval.

Tests cover the original array after a move, a runtime subscript of a
four-element array, two independent captures and a stale write. A late
capture is rejected. P0304 now documents that conversion consumes a
whole value. Its driver test checks that the repair advice names the
missing field, including a nested path. See [the release comparison](../perf/partial/README.md#saving-an-input-before-consumption).

The map with a stated step contract still needs a proof that writing
the step's result maintains the output relation at every index.

### 2026-12-13, a consuming map with a step contract

The library now checks `std::partial::map` for any `MapStep<T, U>`
and const length. Each iteration takes one owned input, calls the step,
and writes its result. The proof keeps occupancy facts separate from
payload equations. It relates the untouched source suffix and the
completed destination prefix to one input snapshot. The final source
is empty and the output is full.

The proof search transports a read across equal indices with explicit
evidence for the target bound. It can also specialize the quantified
result for a generic caller. Changing the source, forgetting the step
equation or changing the caller's index without proof fails with P0312.
[The release probe](../perf/partial/README.md#checking-a-consuming-step)
covers linear tickets, zero length, an invalid step and a false claim
about a result. It returned 12 on LLVM, Cranelift and C. Cranelift
still calls the take and the step inside the loop.

### 2026-12-13, restoring a record on each branch

An `if` immediately followed by dependent proof assignments can now
finish a repair. Each continuing arm checks the proofs with its own
final field values before the join. When the edits start in the arms,
the condition can still observe the whole value. A prior edit that
leaves the record open prevents a whole read or an early return with
the invalid value. Both report P0304. A bad replacement in either arm
fails with P0312.

An inner block can borrow a field, read or change it, and end the
loan before restoring the record. A loan still live at restoration
fails with P0307. The compiler retains the ordinary loan scopes and
join rules. This does not infer a postcondition for an arbitrary
branch expression bound to a local. The release test executes both
arms and returns 34 on LLVM, Cranelift and C.

### 2026-12-13, ending dependent generic products

The checker now saves proof of emptiness while the whole record is
still available. When the fields are taken apart for cleanup, Core
checks the evidence against the array being discarded. This works
inside another record or a tuple, and for nested array dimensions.
An unknown prefix, a missing row or column, a proof about another
array and a separate linear obligation all fail with P0311.

The release test ends newly constructed builders with capacities
zero and 2048 and a linear payload type. It returns 12 on LLVM,
Cranelift and C. No tickets are constructed. The source comparison
caught the Lean reference treating a symbolic array conversion as a
scalar call. It now checks the array length, slot declaration and
payload in both directions. All 888 source cases agree at both pointer
widths and all 448 erasure cases agree under all three policies.

### 2026-12-13, shared bodies and live copies

[The placement checks](../perf/partial/README.md#shared-bodies-and-live-array-copies)
verify two instantiations of each shared body in dev and compare their
specializations against direct release controls. All 800 runtime calls
pass. LLVM matches throughout. Cranelift matches for the combined round
trip but emits extra stack traffic in the split and one-way cases.
All 46 isolated release comparisons still match.

### 2026-12-13, primitive Partible evidence

Standard implementations now provide the one-slot representation at a
generic call for all twelve integer types, bool and char. Passing a slot
through an abstract bound and converting at a fixed associated equality
are separate tests. The combined release program returned 12 on LLVM,
Cranelift and C. The four focused driver tests passed. The same witness
check fails on f32 and f64 even with an unrelated local trait and a
single associated type. No floating-point implementation is included.

### 2026-12-13, conversions under a Partible bound

A function with only `T: ?Discard + Partible` can open an input, finish
the resulting companion and prove that the result equals the input.
Core checks each implementation's associated type. It requires evidence
about the actual snapshot before finishing. An unrelated bound, an
incomplete input to open, a stale snapshot and an incorrect result
contract all fail. This includes P0304 after moving a field through
an abstract generic caller. Replacing that field permits the conversion.

The dev C probe found generic cleanup trying to read a logical tag at
runtime. A union without a destructor has no tag to dispatch on. The
checker still requires explicit consumption of a nonplain payload.
A linear ticket and a payload with a destructor both passed on LLVM,
Cranelift and C in dev and release. A counter added to a separate copy
of the emitted dev C confirmed one destructor call at both -O0 and -O3.
Discarding the full slot still fails with P0311.

[The placement probe](../perf/partial/README.md#shared-bodies-and-live-array-copies)
passed all 1,400 calls. Each new integer, opaque leaf and derived product
conversion matched its direct release control byte for byte on both
native backends. The 46 one-way and round-trip comparisons also matched.
The earlier Cranelift stack traffic with a second live copy remains.

### 2026-12-13, full aggregate loans

The checked `get` and `get_mut` projections take the original place.
Core proves the tags before entry and records equations for the
payloads on entry and exit. The exclusive case recovers the last
payload, including after a direct field or index assignment. The
runtime view uses the same address. A missing tag, a competing hold,
a stale payload, reversed types and access to a private representation
all fail. A generic linear ticket and a zero-length array passed on
LLVM, Cranelift and C in both profiles.

The three new driver tests pass. The focused executable comparison
agrees in all three cases. All 452 erasure programs agree with Lean
in the three modes. The [placement checks](../perf/partial/README.md)
pass all 2,000 runtime calls. In release, LLVM matches the three
direct controls. Cranelift adds 15 bytes to the record read, 20 to
the record write and 34 to the array write. There are no calls in
those bodies. The extra instructions save and reload addresses.

### 2026-12-13, borrowing small array fields

Derivation already supplies one tag fact per leaf. When the quantified
proof is missing, proof search can now assemble those facts using
`Nat.rec`. Each case requires a checked proof at its actual index.
At the end, a successor cannot be at most zero. The kernel checks
the whole term. This fallback is limited to literal lengths up to 16
to bound proof size. Existing quantified proofs have no such limit.

An array field populated by opening a record, the same field populated
one element at a time, a four-element field and a standalone array
literal each returned 12 on LLVM, Cranelift and C in release. Leaving
one field element empty still failed with P0312. Before this change
the complete two-element record also failed with P0312.

### 2026-12-13, generic and slice loans

For a generic companion the checked relation in the Partible bound
provides both the entry proof and the payload at release. A slice
loan additionally records equal lengths. Each payload equation has
separate bounds evidence for the source and the loan. Writing through
a subrange updates the parent snapshot at the original offset.

The three focused driver tests pass. A linear ticket passed through
shared and mutable generic loans on all three release backends. A
slice parameter retained the new payload at a dynamic index. Claiming
the old value or borrowing a range containing a hole failed with P0312.
The executable model and compiler agree on all nine new Core cases.
The placement sweep passed all 2,200 calls. The shared subrange read
matches its direct control on LLVM. Cranelift adds 51 bytes with no
additional call. Reads through the parent of a mutable slot subrange
still need a proof relating its indices to the final slice.

### 2026-12-14, parent reads after a slice update

A mutable subrange updates the parent's list at the original offset.
The Lean prelude proves length preservation, both outside reads and
the inside read at the translated index. The inside proof requires
a bound on the final slice. Returning a short list cannot give the
checker an arbitrary value. The compiler specializes these proofs
and the kernel checks the terms.

The four focused driver tests passed. The parent returned the changed
slot and both neighbors on all three release backends. A stale value,
either neighbor claimed to be the new value and an attempted read
of a preexisting empty neighbor all failed with P0312. A separate
test checked a parent read after a function updated the slice parameter.
All 19 Chapter 13 tests passed with the 812-case corpus. The five
executable loan and range cases agreed with Lean, including three
shared generic bodies. The preceding slice implementation passed all
90 Partial driver tests and both 888-case type comparisons.

The [release probe](../perf/partial/README.md#borrowing-full-storage)
checks both subrange paths. All 2,400 calls passed. A private fixed
field projection is now emitted directly for a shared or exclusive
borrow with no other work in the callee body. This removed two calls
on Cranelift. The write still costs 117 additional instruction bytes.

With a warm library, three alternating checks on the development
compiler had median process CPU times of 646 and 678 ms before and
after for an ordinary range write, and 2,264 and 2,014 ms for the
quantified slice parameter. The samples varied too much to infer
a speedup. The new four-element check with three exact parent equations
and three reads took 34.0 seconds of CPU. That proof cost remains open.

### 2026-12-14, unchanged elements inside the loan

After a write to the second element of a two-element loan, a read
of the first can still refer to the loan's initial snapshot. The
compiler uses the original pointwise payload equation to recover
that element of the parent. It proves equality of snapshots before
projecting to models. With the parent initially containing 3, 4, 6
and 2, writing 11 through the second position of the 1..3 slice
preserved 4 at parent index 1. Claiming 11 there failed with P0312.

The four positive and four negative single-file examples for RFC
0075 had the intended verdicts and rejection codes. The separate
privacy fixture uses obsolete syntax. The cross-module driver tests
reject private construction and private companion access.

### 2026-12-14, float companions

Chapter 13 can check an abstract conversion on each float width and
the generated methods on a product containing both widths. An opaque
scalar snapshot pairs unit with a bounded bit pattern. It has no
arithmetic laws. A stale equality and finishing without writing the
second field failed with P0312. The wrong width failed with P0225.

The three release smoke programs returned 12 on LLVM, Cranelift and C.
Their entry points exercise empty storage. The functions taking float
arguments were checked but these runs did not execute float arithmetic
or test the foreign calling convention. The three additional Core
fixtures bring the corpus to 815. Regenerated typed coverage and the
slice snapshot record following the slice changes. The unblessed
typed tests passed.

### 2026-12-14, empty construction under a bound

A Partible parameter may construct its companion with `T::uninit()`.
The erased construction carries the exact empty snapshot. The checker
can end or replace that value. A second empty value of the same type
cannot authorize dropping an opened linear payload. An associated
equality exposing a slot lets the result state its empty tag.

The mixed test passes a record containing an array through generic
code before writing a linear ticket. Its first run exposed an invalid
model for sequence fields in record snapshots. Both kernels now
project the bounded list and model its elements. The program returns
12 in dev and release on LLVM, Cranelift and C. Removing the returned
tag proof blocks the write with P0312. Ending an opened generic value
with no consumption fails with P0311.

The five focused driver tests passed, including the moved-field
diagnostic. Three new model fixtures bring the corpus to 818.
The erasure comparison agreed on 461 programs in all three modes.
All 2,700 placement calls passed. The three new empty replacement
functions matched their respective direct controls byte for byte
on LLVM and Cranelift in release. These controls measure generated code
and cannot establish a runtime speedup.

### 2026-12-14, concrete empty leaves

A single driver test checks integer and boolean slots, inferred and
explicit arguments for a linear opaque product, a user-defined method,
a private method and five negative cases. The mixed program returned
12 on all three release backends. The constructor elaborates to the
existing Empty variant after checking the closed companion choice.

### 2026-12-14, heap charter

[The heap charter](../lean/Proverb/HeapCharter.lean) uses a single
carrier over the program's types. A valid stake agrees on the address,
type, tag and payload at each logical identity. A shared owner cannot
change that observation while preserving every possible frame. Two
zero-sized cells at one address can still have independent authority.
The proof connects the earlier single-cell operations to the ledger's
split, merge and update rules. Range lookup uses logical indices even
at zero stride. Exclusive range conversions preserve the other stakes.
A returned spare slice may have holes. Commit still requires a full
prefix and empty suffix and leaves the block's combined stake unchanged.

The proofs use a common denominator for fractions. They describe the
stored snapshot and leave allocation, ownership of the block, source
permission records and actual memory access to separate checks.

### 2026-12-14, public fullness evidence

`T::full(p)` refers to the exact companion snapshot in a contract.
Passing a type parameter forwards its own predicate. A concrete call
specializes it to the checked slot tags used by structural loans.
The caller can supply a literal, write fields and array elements, or
rely on the postcondition of a checked function. Proof search exposes
the substituted predicate before looking for the individual facts.
The kernel checks the original application.

Seven focused driver tests passed. Fullness survived calls through
different type parameters and a mutable replacement. A missing tag,
a taken value, a missing premise or postcondition, and a stale final
state failed with P0312. Naming the wrong parameter failed with P0200.
The 820-program corpus passed the 19 Chapter 13 tests. The runnable
contract case agreed with Lean with and without code sharing. The
462-program erasure comparison had no disagreements in any mode.

All 46 isolated release comparisons matched. All 3,000 placement
calls passed. The [contract wrappers](../perf/partial/README.md#generic-fullness-contracts)
match direct controls. The [two-push builder](../perf/runtime/SLOTS.md#after-generic-fullness-contracts)
still costs more on Cranelift. The 2,048-element builder retains
an 8,256-byte helper frame there. The LLVM entry uses no stack.

Five alternating warm checks, pinned to CPU 4, compared the development
compiler with the generic empty implementation to the compiler with
public contracts. Median process CPU time went from 1.55 to 1.44 s for
a range write and 1.63 to 1.74 s for the ticket and record program.
The latter ranged from 1.41 to 1.75 s before and 1.35 to 2.15 s after.
A separate three-sample run had the opposite sign on that program.
The variation does not establish a compile-time improvement. The
type checker, elaborator and driver used unoptimized development
settings. These times include loading the checked library.

### 2026-12-14, explicit permission records

All 97 Partial driver tests passed on the preceding construction and
fullness revision. The separate Lean kernel executable still supplied
the old equation to one abstract finish. The fixture now supplies
the checked predicate on the selected projection, with the same
positive and negative outcomes.

Concrete records now elaborate to the existing Core permission record.
The public state and the owned deed occupy different lists. The tests
use explicit arguments in accordance with RFC 0003. Implicit use
would require a checked Fungible implementation. These tests check
permission parameters and their contracts. They do not allocate or
dereference memory, nor do they create a heap deed.

A parameter containing a slot snapshot can establish its tag for a
reader. The same address with a different identity fails with P0224,
as does the same identity at another address. No fact about one
parameter proves the state of a second. Two exclusive calls preserve
the final snapshot. Ending an unconsumed linear record fails with
P0311. A second program checks a deed indexed by its sibling state
and rejects a stake of the wrong type. Both driver tests and four
replay tests passed. The recorded type and elaboration suites passed.
One more accepted declaration reaches the typed tree.

On CPU 4, five alternating warm development checks had median process
CPU times of 1.32 and 1.27 seconds on a range write, before and after.
The ticket and record program measured 2.21 and 1.79 seconds. The
overlapping ranges and other concurrent tests preclude a speed claim.

### 2026-12-14, payload identity

A generic storage permission carries the payload's nominal identity
and its snapshot type as separate erased indices. Lean and the Rust
kernel distinguish fixed-width integers from pointer-sized integers
even on a target where their snapshots agree. In a separate Lean run
I replaced the identity with the snapshot type. The wrong call then
passed while the same-type control still passed.

The 19 Chapter 13 tests passed, as did a separate comparison of 192
pairs of nested type arguments. The new runnable Core case matched
Lean with and without shared generic bodies. Source calls accepted
explicit and inferred type arguments, abstract parameters, a nested
array, a tuple and a linear product. Substitution of usize for u64
failed with P0200. A different cell identity failed with P0224.
An empty state did not satisfy a full-state reader (P0312).

Five alternating warm development checks measured median process CPU
times of 1.52 and 1.44 seconds on the range program and 2.06 and
2.12 seconds on the record program, before and after. Both samples
overlapped under concurrent load. These checks exercise explicit
parameters of runtime functions. A separate erased generic helper
still failed when returning its own permission. Bounds beyond
`?Discard` on the permission declaration, const parameters on that
declaration and payloads with unrepresented indices remain unsupported.

All seven focused driver tests passed, including the four replay tests.
The recorded type, typed tree and elaboration suites passed. Erasure
matched Lean on 463 programs in each of the three modes. The separate
Lean kernel executable from the preceding revision also completed,
including all 122 deed cases and 611 JSON round trips.

### 2026-12-14, checked permission steps

A checked helper can return a record literal and take a record apart
with a complete by-value pattern. Construction and opening invoke the
two rules generated from the Core declaration. Opening substitutes
the incoming record’s state in the types of its owned fields. A
caller cannot extract those fields by projecting a snapshot. A
logical parameter used only to initialize state must be kept even
when the result type does not mention it.

Generic helpers now carry distinct payload identities, snapshots and
models where needed. Before the change a generic identity function
failed to return its own argument. One intermediate version also lost
an explicit logical parameter needed to initialize the slot. Both
examples pass. The driver tests also check composition and different
field order. Changing the asset, state or ownership fails with P0224.
Reusing a moved permission fails with P0310 at its second use. These
tests use a concrete test charter. No trusted heap call is involved.

One negative test initially changed a callee to borrow its argument
but still passed the argument by value at another call. Isolating the
callee exposed the intended P0224. All eight storage and replay tests
then passed, as did the three recorded suites and workspace Clippy.
The preceding GitHub model job found a source comparison difference
on the expressions for a deed field. The Lean source reference now
checks those expressions in the scope of the indices and sibling
state. No decided example changed.

### 2026-12-14, pointer observations

The opaque pointer model has separate address and cell observations.
Two generated cases check that a copy retains the cell and that
another pointer with an equal address cannot stand in for it. In a
separate run, using the address equality as evidence for the cell
equality failed. Weakening the required result to address equality
made the same proof pass. This adds no runtime field or memory access.

The first local test binary still expected 822 cases and failed all
three count assertions. With the two exported examples counted, all
20 Chapter 13 tests passed over the 824-program corpus. Erasure
matched Lean on 464 programs in each of the three modes. The pointer
examples have parameters and no runnable entry point. The targeted
execution comparison ran zero programs.

### 2026-12-14, logical addresses in source

The Lean prelude checks the representations of `Addr` and `CellId`
against the two declarations in `std::mem`. A pointer's `addr` can be
used in a contract or a permission index. It does not read memory.
The generic and concrete copy examples passed, including a pointer to
unit. A different pointer failed to prove the postcondition (P0312)
or to supply a permission at the required index (P0224). Swapping the
types failed with P0200 and private key access with P0204. In an
isolated Lean run, removing the binding and reserved-name checks
let all three bad Core examples through.

The Chapter 13 suite passed all 20 tests over 828 programs. Both
standard library coverage tests passed. The recorded type tests
initially flagged two more declarations and line shifts for `replace`
and `swap`. After regeneration and review, the recorded types, typed
trees and elaboration suites passed. Workspace Clippy also passed.

Across five paired warm development checks, the medians for process
CPU time changed from 1.70 to 1.73 seconds on the range example and
2.08 to 2.00 seconds on the record example. Both sets of samples
overlapped under concurrent load. These checks preceded a diagnostic
fix for runtime uses of `addr`.

Both returning `p.addr` at runtime and assigning it to a local initially
gave the internal error P0900. The source checker now reports P0213 at
`addr` and suggests a contract, a proof or comparing pointers. All ten
focused driver tests passed, including these errors, the whole-value
conversion requirement and the four replay tests. The Lean source
comparison reported no disagreements on 888 programs at 32 bits and
890 at 64 bits. The two diagnostic examples were added between passes.

### 2026-12-14, nested permission records

The original source classifier recognized a direct deed. A helper that
only forwarded an outer record failed with P0900. The declaration now
identifies a permission, independent of nesting or the order of files.
A helper can pack, transfer and open a pair of nested wrappers. A
mismatched asset and a different cell at the same address failed with
P0224. Taking the inner permission twice failed with P0310. Changing
a u64 payload to usize failed with P0200.

A separate experiment with an unannotated outer record allowed a
linear ticket to disappear. The old executable checked the program and
only warned about an unused parameter. The new declaration check
enforces `types.class.discard.fields`. A wrapper containing a linear
permission must account for it explicitly. The Core check also applies
to unused declarations. A separate Lean run generated 72 chains of one
to six records in both declaration orders. All matched the expected
result, including 40 rejections.

A logical helper over `Ptr<T>` needs the target's snapshot type at
instantiation. Passing only the model made the generic call at u32
fail even for the same pointer. Tests now also exercise a tuple target
and abstract forwarding. This still leaves heap authorization and
implicit cell selection to the memory operations.

The first twelve driver checks passed. The recorded source suite then
found P0213 on two arguments in the allocator example with a missing
standard library declaration. The source checker now distinguishes an
immediate argument of a logical or unresolved call from a runtime read.
No expected result was changed.

Five paired warm development checks changed median CPU time from 1.81
to 1.86 seconds on the range control and 2.16 to 2.07 seconds on the
record control. The samples overlap under load. These compare the
wrapper classification before adding the separate linearity checks.

All 13 driver tests passed, including the whole-input diagnostic,
the authority tests and replay. All 20 Chapter 13 tests passed over
835 programs. The recorded source types, typed trees, elaboration
and workspace Clippy passed. Lean and Rust agreed on 890 source
programs at 32 bits. The previous push failed three GitHub tests.
The type, elaboration and diagnostic mark recordings all pointed to
the same allocator regression. The marks test still needs a rerun.

### 2026-12-14, state proofs in permission records

A permission can carry a proof about its state and the snapshots of
permissions it contains. The generated constructor now requires the
proof at the actual arguments. Opening the record transfers the inner
permissions once and recovers the proof at those bindings. The Core
check rejects data hidden where a proposition is required, including
a bare snapshot. A run of 75 generated layouts agreed with the expected
outcome in each case. It rejected 64, including a proof referring to a
permission introduced later.

The earlier constructor rejected even the valid proof as a permission
passed by value. The earlier opener accepted a valid equation and
rejected an unrelated result. The first source implementation still
lost the proposition on a tuple result. The checked step signature
now determines the proof at a tuple binding. Source locations for a
step follow its actual statements.

A helper saved the state of a renamed permission, transferred it to
another helper and packed the result with its returned proof. Changing
the saved value failed. The first 15 driver tests passed. The initial
Chapter 13 run passed all 20 tests over 841 programs.

A full tag alone does not identify the stored payload. A second test
uses a logical constructor at `Snap<Slot<T>>` and checks the equation
against a specific payload. The earlier compiler rejected even the
declaration. The new version accepted the matching equation and
rejected both an unrelated payload and a proof of the tag alone.
The model also rejects transferring the permission between two
pointers when the address is fixed but the cell is changed. The first
isolated check expected a join error. The permission argument itself
failed with `core.check.call`. The paired cases check the exact rule.

The source comparison for the preceding pointer work agreed on all
890 programs at both pointer widths. A concurrent erasure comparison
using the previous compiler encountered the newly exported cases
and rejected the first proof argument in each mode.

Five alternating warm development checks compared the version before
the linearity and proof checks with the version supporting proof
fields and tags. Median process CPU time went from 1.47 to 1.53
seconds on the range control and 1.90 to 1.87 on the record control.
The samples overlap under load and predate the exact payload change.

GitHub's model job on the preceding commit passed each verdict, all
122 cross-checks and all 626 JSON round trips, but failed its count.
I had added the wrapper family to the test loop and missed it in the
two totals. The loop and both totals now use one list. An isolated
count check with the additional cases got 636 expected and 636
generated, including 17 wrappers. Omitting that family failed the
same check.

The final local runs passed all 16 targeted driver tests and all 20
Chapter 13 tests with the 845 exported cases. The litmus marks check
also passed. The full Lean executable and a fresh comparison of
erasure with matching fixtures were still running at publication.
These are checks of permission records. They do not yet exercise a
heap accessor.

### 2026-12-14, implicit cell indices

The fresh erasure comparison with the proof cases agreed with Lean
on 472 programs in each of the three modes. The workspace Clippy
check and the two type and three typed-tree recording tests passed.

The short form of a standard memory permission takes both observations
from the pointer in `p.addr`. An alias of the declaration works too.
A test checks both Core terms, preserves an explicitly written cell,
and rejects transferring a permission to a different pointer. A bare
address and an ordinary field called `addr` both fail with P0224.
A user record with the same name still requires all its indices.
These source tests use a stand-in for the standard declaration.
It has no memory access and supplies no authority.

### 2026-12-14, exact memory shares

The heap uses one asset per program as required by `core.ghost.heap`.
I had used the allocation origin to pick the ledger in the cell and
range steps. The origin now selects the cell inside the stake. Two
allocations with the same addresses and offsets can have full shares
at once. The proof uses their distinct cell identities.

The logical type `std::mem::Frac` has private fields. A full share
written as `1` at a known logical fraction type calls a checked
library constructor. The typed tree records this call and the call
to `Frac::half()`. No grant of memory access follows from either.
Lean relates each share to the ledger by exact multiplication.
The whole share is equivalent to exclusive ownership for a matching
deed. Splitting yields two half shares and neither authorizes a write.
All 4,355 cases for ledger widths 0 to 64 and units 0 to 66 agreed
with the expected result. The audit of 22 declarations reported
only standard Lean axioms.

The first whole and half constructors failed to produce typed trees.
The old source checker lost the expected type on a logical field
initializer. It accepted a Boolean where a Nat was required. A
trial using typed locals passed. The same literals now work directly,
as the Lean source checker already required. The earlier comparison
agreed on 890 programs for the first width. Its second pass picked
up the new example with the old compiler and disagreed only there,
on three numerals and the missing P0200.

Both type and all three typed-tree recordings passed after adding
the new diagnostic example and recording four additional standard
declarations. The first driver run passed, including rejecting
fraction changes in both directions. Workspace Clippy passed.
The cold run with a fresh standard library took 331 seconds under
load. Five alternating warm checks per version measured median
process CPU time of 2.30 and 1.88 seconds for the range control
and 2.28 and 2.20 for the combined control. The samples overlap.
These are compile checks. No runtime improvement is claimed.

The strengthened driver test also passed. It requires P0204 for
private construction, P0200 for non-fraction numerals or a local
namesake, and P0224 for changing a permission index. With the new
compiler the first width agreed on all 891 programs. The other
width and full model run were pending. These checks establish how
shares are represented. Memory access still needs the heap deed.

### Checking the two borrowed records

A `Fungible::same` implementation must prove equality of the snapshots
of its two borrowed arguments at the declared indices. A proof of
`a = a`, a weaker conclusion, or a proof at a different index cannot
establish that law. A receipt consisting only of proofs and primitive
deeds is determined by its indices. The elaborator still checks the
operands of both snapshots. A record with a value or a nested record
needs evidence of agreement on its state.

The 20 Chapter 13 tests passed on 849 fixtures, including four new
model cases. The driver and replay selection passed all 18 tests,
including the whole-value boundary, and the public agreement example
accepted one law and rejected four invalid ones with P0312. The
earlier pointer and share changes also passed the reference type
comparison on 891 programs at each pointer width. The preceding
model run passed 533, 122 and 636 checks and the three erasure modes
agreed on 472 programs each.

### Shared record arguments at calls

For a runtime function that implicitly borrows a record, the
implementation of `Fungible` must cover every index independently.
A law for a single row, a single payload type or only the diagonal of
a pair does not cover the whole family. Core checks the body of the law
and checks the selected loan against the instantiated signature.

The call tests distinguish two rows, the address of each of two
pointers, and different payload types at the same address. They exercise
explicit parameters, unnamed permissions and the reservation of a
mutable argument before shared lookup. The driver covers the actual
public contract with `Ptr<T>` and checks for P0224 on a missing law,
address or payload match and P0312 on an invalid law. These examples
check borrowing a permission. They perform no memory access.
All 19 driver and replay tests in this selection passed. The selected
whole-input regression also passed again. Workspace Clippy passed.

### Fixing the share before lookup

The caller can pass a logical literal, a checked fraction expression in
braces, or a parameter from its own signature. A permission in scope
cannot fill an omitted explicit index. With only a whole share in scope,
`inspect()` still requires the caller to write `inspect<1>()`. With
only a half share, `inspect<1>()` fails with P0224. The CLI also rejects
`inspect<2>()` with P0200. The test uses the standard library's actual
`Frac` constructors and checks the resulting Core calls.

The model passed all 537 behavior cases, 122 deed comparisons and 640
JSON round trips including the four new receipt equalities. The recorded
type and typed-tree suites and workspace Clippy passed. The CLI check
of the share cases passed, including the missing-index diagnostic.

### Erased transfers

A checked step can borrow, consume and return an indexed record in its
contract. A step that transfers a permission twice in succession must
receive it back from the first call. A shared permission cannot be
returned as owned. The same entry cannot be consumed twice or used
for a conflicting borrow. Core checks the step body and each call as
ordinary erased code.

The three source tests for shared runtime calls, shared steps and owned
steps passed together. They cover two transfers, mutable reborrowing,
wrong indices, duplicate outputs and conflicting arguments. Clippy
passed. The preceding runtime lookup and share revision passed all 20
selected driver and replay tests and the recorded elaboration suite.
Proof outputs in a step's contract and explicit permission lists are
separate from this selection.

### Carrying an owned record through runtime control flow

A successful transfer removes its input and introduces a new permission
of the declared output type. At a join every predecessor supplies its
owned records as Core parameters. A fresh result from one arm can meet
the same type as a retained permission on another. Shared and mutable
loans stay lent. Loop entry, back edges and exits use the same checks.
A tail loop exposed an independent bug in a bare `break`. The compiler
now assigns the unit result before leaving the loop.

The combined CLI example holds two tickets at distinct pointer
addresses. It transfers a different ticket on each arm, then uses
`while`, `loop`, `continue` and `break`. Both original indices must
return exactly once. The driver rejected borrowing in place of an
owned input, duplicating a result, changing the payload type and using
the same permission twice. All 21 selected driver and replay tests and
10 source test groups passed. Workspace Clippy passed. These are
compiler tests on permission records, ahead of real heap operations.

### Explicit entries and named results

Ordinary arguments and explicit permission entries can determine a
direct logical index. The checker reserves written entries first and
never infers an index from an omitted permission. A sparse result
pattern can bind one returned permission by label. An unbound returned
permission is still available at its own type. This works with runtime
calls and erased steps.

All 12 source test groups and workspace Clippy passed. The tests
include positional and named outputs, wrong labels selecting the other
index, and attempts to share a permission reserved for consumption.
The recorded types, typed trees and elaboration passed on the named
output revision.

### Erased steps inside runtime functions

Runtime and erased calls now draw from one set of live permissions.
A spent input is unavailable to either kind of call. A step can bind
a result and consume it later. Only the logical results of a step reach
the next branch join. An unchanged pointer can lend the receipt for
its cell. Replacing the pointer before lending that receipt fails.

The mixed call example failed before this change. Keeping the unit
temporary live on just one arm also failed the join check. All 13
source groups passed after the fixes. The preceding runtime version
passed all 23 selected driver and replay tests, including execution on
LLVM, Cranelift and C, a moved receipt and the whole-value check.
The two new release comparisons in `perf/partial/steps.prvb` and all
46 existing ones matched their direct controls. These measurements
cover erased receipt operations without heap access.

The preceding explicit-argument revision matched the Lean reference
on 891 programs at each pointer width and 474 erased programs in
each of the three specialization modes. Workspace Clippy passed
again after the pointer cases.

### 2026-12-14, borrowed deed fields

A shared argument can read a primitive deed inside a live record.
The checker instantiates the field's type at the parent's indices
and saved state. Two shared arguments can borrow the same parent.
Taking or exclusively borrowing that parent in the same call fails.
A state field cannot serve as a deed. Neither can a field of an
already consumed record. For this last new case I initially expected
a call error. Lookup correctly rejects the absent local earlier.

All 545 Lean behavior examples passed, including eight new cases.
The 16 exported files matched the focused export. All 20 Rust Core
tests and 24 selected driver and replay tests passed, including the
whole-input diagnostic, shared validation, subsequent consumption and
a rejected use after transfer. Workspace Clippy passed. The source
test uses a small storage charter and does not read heap bytes.

### 2026-12-14, nested permission snapshots

A nested record contributes its snapshot to its owner's state. The
ordinary generated constructor takes the owned field and evidence that
this description is its actual snapshot. Opening recovers both. The
equation is checked like any other proof. These generated fields have
no source identifiers and carry no runtime data. The declaration can
precede the nested type.

A proof hole in a step's tuple result previously lost its expected
type. Propagating the proof component lets the step return an owned
child and evidence of its state. Substituting an unrelated wrapper with
the same type, address and cell identity fails with P0312. The test
uses generic snapshots of slots and does not assume agreement.

All 549 Lean behavior examples passed. The 20 Rust Core tests covered
861 exported cases. All 15 source test groups and 24 selected driver
and replay tests passed, including ordinary moves followed by conversion
after repair. Workspace Clippy passed.

### 2026-12-14, shared child permissions

Both ordinary and erased calls can take a shared child of a live
permission record. The checker finds the parent's proof tying that
child to the saved snapshot. Neither a sibling's evidence nor a
standalone description works. The parent stays reserved during the
call. Only explicit field loans select these child permissions.

Initially the checker lost the child's type when substituting a
projection in a returned proof. Both kernels now recover the shape from
the field's declared logical type. All seven focused Lean exports had
the expected results. I stopped an earlier full run when the returned
proof case revealed this gap. The previous snapshot revision passed
549 behavior cases, 122 deed comparisons and 652 JSON round trips.
The new Rust suite passed its 20 tests over 868 exported examples,
16 source test groups, 25 driver and replay tests and workspace Clippy.

The separate Lean heap model now proves that two shared permissions
at a common cell and fraction describe the same typed state. A single
exclusive deed can be read twice without counting it twice. Joining
that deed with itself would violate validity. The HeapCharter target
built successfully. The model proof uses classical reasoning and is
not a proof term exported to the program checker. No assumption about
a user's heap or charter has been added.

### 2026-12-14, preserving an independent live array

The new forwarding test failed on the old backend. A single element
write had prevented any reuse in that body. Marking the affected root
as mutable removed the extra copy in the split round trip. Reading an
inline projection after the last write removed the remaining temporary
store in the one-way conversions. The new overlapping-write case
checks that the earlier value survives.

All nine forwarding tests passed. The x86-64 Linux placement comparison
passed 3,200 calls, including the two new entries in both profiles.
The 48 separate release object comparisons and workspace Clippy passed.
[The measurement notes](../perf/partial/README.md#shared-bodies-and-live-array-copies)
include instruction counts and alternating compile-time samples.
Cranelift still emits extra instructions for the five borrowed controls.

### 2026-12-14, borrowed view placement

The broad pass over the preceding array and nested-loan changes passed
all 121 driver and replay tests. On Cranelift a borrowed address and
the pointer used to view it could occupy two stack slots. Straight-line
release bodies now keep pointer temporaries in registers unless their
own storage must remain observable. Parameters, functions with control
flow and existing stack aliases keep their previous placement.

All five Cranelift unit tests passed, including the distinction between
using a pointee and escaping the address of the pointer. The placement
script passed 3,200 runtime calls. The 48 separate release object
comparisons matched. The five borrowed cases improved by 10 to 40
instruction bytes. Cranelift still copies more aggregate data than
the direct controls. The script now enforces the smaller differences.

On the borrowed examples I alternated debug-built compiler revisions on
one pinned CPU, with one worker, a warm standard library and all 225
native functions rebuilt. An initial eight pairs during another rebuild
had Cranelift medians of 42.2 and 60.8 ms. A repeat with 12 pairs gave
44.6 and 42.6 ms, native lowering 4.26 and 3.99 ms, and total CPU
time 4.18 and 4.15 s. Other builds overlapped the end of the second
run too. The direction changed between runs and the ranges overlap.
These measurements cannot resolve a small change in compile time.

### 2026-12-14, evidence on a borrowed permission

The old compiler rejected a direct empty proof and a nested full proof
with P0312. The new snapshot stores a dependent proof over its own
data, using the existing record proof representation. The constructor
must supply it. A proof referring to the owned child is checked both
at that child and at its saved description, whose equality the
constructor must already establish. Opening still yields the original
proof about the owned field. The child stays with the parent on reads.

The first version lost the shape of a saved snapshot bound inside the
proof family. Both checkers now recover the declared shape. Six focused
Lean exports cover a borrowed state, a nested child, a substituted
index with the same name as a field, and attempts to use another
record or the data itself. All 20 Core tests passed over 874 exported
programs and 17 source test groups passed. A mismatched proof at
a runtime or erased call previously produced an internal error. It
now produces P0312 at the call. The new tests also exercise inferred
evidence and an explicit proof argument. These are permission checks.
They do not create heap cells or allow a snapshot to grant ownership.

The 562 Lean behavior cases passed. All 26 selected driver and replay
tests passed, including the whole-value diagnostic, and workspace
Clippy passed.

### 2026-12-14, a charter parameter on storage

An indexed permission can now be generic over its charter as well as
its runtime payload. Each use passes the carrier and its checked charter
implementation. A runtime payload keeps its nominal identity and snapshot
type separately. Two new Lean programs distinguish borrowing the exact
deed from substituting a different charter on the same carrier.

The private helpers in std::mem use this to check the ledger part of an
exclusive update, a change of description, and splitting and joining
shares. They require the charter's preservation proof for each change.
Each result carries the exact updated state. A proof hole is checked at
the call, after the indices are fixed. An undetermined index gets P0321.
An invalid update or a proof about the wrong borrowed pair gets P0312.

These helpers cannot grant access to memory. The concrete heap asset,
the correspondence between its observations and physical storage,
and the checked accessors are still required.

The 20 Chapter 13 tests passed over 876 exported fixtures. All 18
source groups and 27 selected driver and replay tests passed, including
the whole-input check. Workspace Clippy passed. Both native backends
passed the combined 3,200 placement calls and 48 isolated release
comparisons. The extra instructions on Cranelift borrowed projections
persist.

### 2026-12-14, empty and live cell descriptions

The private VacantStake wrapper requires an exclusive deed and evidence
of an empty slot. LiveStake carries a share and the payload snapshot,
with a checked equation about the outer slot. Reopening either wrapper
recovers its original storage and the corresponding tag proof. A live
split preserves the payload in both halves. Rejoining requires agreement
and the charter proof and recovers the same payload.

The standard library checked with the new definitions. The targeted
driver test accepts a full cell holding an empty Slot and rejects six
variants, including treating the inner tag as evidence for the outer
one, claiming a different payload state, and upgrading a read share
to exclusive ownership. No new trusted declaration is involved. The
private wrappers still need the concrete heap instance and accessors.

### 2026-12-14, borrowed release controls

After b58546be all 124 selected driver and replay tests passed.
The expanded Lean run passed 564 behavior, 122 deed and 667 JSON
cases. The new straight-line placement pass then passed all eight
Cranelift unit tests, the five array, native ABI and Cranelift testkit
tests, workspace Clippy and 3,200 placement calls. All 48 isolated
release comparisons still match. The four borrowed record, array
and slice update controls now also match byte for byte on Cranelift.
The slice read reuses one argument register and is four bytes shorter.
All five match byte for byte on LLVM. See the [assembly comparison](../perf/partial/README.md#borrowing-full-storage).

With a warm library, one pinned worker and the same 225 native
functions rebuilt from scratch, ten alternating pairs of debug-built
compilers on the borrowed sample gave median Cranelift times of 45.6
and 36.3 ms. Native lowering work went from 4.40 to 3.52 ms. Median
total CPU time went from 4.10 to 3.92 s. An earlier eight pairs during
concurrent testing had higher times in both builds. These controls
show no compile slowdown on this sample. They do not measure a cold
standard library build or establish end-to-end compiler speedups.

### 2026-12-14, ordered range transfers

The heap model now proves that splitting one region yields exactly
the two stakes for its prefix and suffix. This holds for an empty
piece, a nonzero starting index and zero stride. Reassembling the
parts recovers every original state. Joining independently updated
parts requires matching origins, adjacent indices and addresses,
and the same share.

The private RangeStake records the ordered list of slot snapshots
and evidence that its extent matches the endpoints. The standard
library proves the length of list concatenation by induction. Splitting
checks the cut and the content of both pieces. Joining derives the
extent of the result and returns the concatenated observations.
The two operations require the charter proof for the exact transfer.
They do not authorize a pointer dereference.

The driver checks the library definitions in isolation. Negative
cases cover the wrong length, changed origin or address, an overlapping
interval, different fractions, reversed payloads, a reused deed and
a private import. The elab test separately checks the model of a
borrowed list of logical slot snapshots. Updated the recorded standard
library types through the test harness and reran both snapshot tests.

### 2026-12-14, the two parts of a reservation

The source library proves length and append laws for mapping logical
lists. It uses these laws to describe live ranges by their ordered
payload snapshots. A vacant range requires exclusive ownership and
evidence for every outer tag. The private commit step derives the
cut and the remaining extent from the full list, the payloads and
the empty suffix. The separate live join appends the payloads in
order. Lean proves the source predicate equivalent to Ready. Both
layers distinguish an empty outer slot from a live empty inner slot.

A pure helper using only snapshots receives the exact snapshot type.
A helper taking both the model and the snapshot has separate binders.
Custom Model definitions retain their existing calling convention.
Named lemma results in a permission step now use the proposition at
the actual arguments, as they already do in executable bodies. The
driver reports a failed proof at the binding that introduced it.
The two focused driver tests check the positive steps and eleven
rejections. All 19 source test groups, the type snapshots, workspace
Clippy and the Lean library passed. The allocator model proves
uniqueness, exact size, allocation and free using ordinary ledger
updates. Zero bytes contribute an empty stake and cannot be freed.

The borrowed release controls passed 3,200 calls and 48 identical
bodies on the compiler with these changes. The direct and public
Filling body hashes on both backends are unchanged. In ten alternating
warm pairs on one worker, rebuilding 225 functions, median total CPU
was 4.71 s with the earlier placement compiler and 4.87 s with these
changes. Wall times were 5.84 s and 5.59 s and median Cranelift times
were 48.3 ms and 45.5 ms. Other tests ran concurrently. This does
not exclude a small checking regression, and the cold standard
library incurs extra proof work. These are debug compiler samples
for release code. The private steps still require a concrete heap and
allocator implementation before they can provide runtime access.

### 2026-12-13, holding the allocation across a reservation

The private reservation carries one allocator deed for the entire
capacity. The original prefix and the allocation stay together while
the spare range is out. Restoration accepts holes but requires the
same origin, interval, stride and exclusive share. Only commit can
promote a full prefix with an empty remainder. Lean proves that taking
the spare range out preserves the combined backing.

An exclusive cell ledger step can add or remove one outer full slot.
Finishing requires the payload to be exactly the claimed full slot.
The steps still require the charter's frame proof. They neither access
bytes nor authorize physical retyping through an arbitrary charter.
A proof field named with `let` uses the indices and saved state of the
actual child from which it was read, in both runtime and erased bodies.

Five focused driver tests, all 19 source groups, regenerated type
snapshots and their unblessed rerun, workspace Clippy, formatting and
the Lean build passed. The placement checks passed all 3,200 calls.

### 2026-12-13, one slot at a pointer

Heap.deed is the interpretation of the private sealed HeapDeed field.
The compiler emits its nominal type, snapshot type, cell, address,
share and current slot state as indices. It generates neither pack
nor unpack for the field. Unlike a generic CellStorage parameterized
by the caller, this permission can be used by the two trusted storage
accessors. No code constructs a fresh heap deed yet. A machine heap
observation can now be absent, present with an empty slot, or present
with an exact payload. Lean proves agreement for a borrowed share
and preservation of every other logical cell across restoration.

The checked write_slot and take_slot functions borrow the slot
and call ordinary Slot methods. Their proofs need the exact snapshot
even when a custom model drops information. The accessor hold lasts
through a call using the slot as its receiver. On release the proof
of the returned state is available on the originating record. The
storage IR operation converts only a pointer to a pointer to its own
one-layer slot. Calls with a dynamic payload in a shared body currently
require specialization.

A test compiles three clients in the memory module and checks their
Core before erasure. A small runtime IR harness then provides an actual
uninitialized cell between two guards. Only its scalar interface is
exported. On x86-64 Linux it passed 100 write, read and take cycles
on LLVM, Cranelift and C with and without optimization under both
specialization policies. No timing claim follows from this harness.
Separate cases reject manufacturing a deed, writing through half a
share, substituting a pointer with an equal address, taking without a
full tag, retaining stale evidence and overlapping two exclusive loans.
The private permission is an abstract interface to the modeled heap.
Linking this interface to allocation and to the agreement proof needed
by implicit public contracts remains open.

### Returning payload loans

The Lean and Rust checkers count a copy as a read when checking the
arguments at a call. Only the places borrowed by the accessor and the
corresponding logical arguments remain held afterwards. The paired
Core cases forward the same shared result through a copied local and
a borrowed parameter, then swap the arguments. Lean accepts the first
and rejects the second at `core.check.accessor-def`.

The generic private `read_slot` and `edit_slot` borrow the payload of
a full slot. The exclusive contract restores its full tag and the
exact replacement snapshot. The guarded three-backend test now reads,
edits and takes the replacement in each of the 1,200 cycles. Separate
checks reject a read without fullness, an edit on a half share and a
stale snapshot after editing. These checks use explicit permission
parameters. Integration with the public permission contracts is open.

For the preceding change to exact write and take snapshots, ten
alternating single-threaded object builds of `perf/partial/borrowed.prvb`
recomputed 225 native functions in both builds. Median process CPU time
was 5.48 s before and 5.43 s after. Wall times on the shared host were
5.70 s and 6.03 s. All 48 release open and finish comparisons and
3,200 placement calls passed. The direct and public filling code
hashes were unchanged on both native backends. Cranelift still emitted
different code for the public loop and its direct control.

### Returning a range of slots

The checker control for the accessor change used two release binaries
on the same machine. Single-worker checking took 2.93 and 2.58 ms
on small, 17.42 and 16.24 ms on long (before and after). These
`bench-run` measurements in `perf/log.jsonl` overlapped other builds.
They do not establish a speedup.

The two additional approved storage accessors operate on a sealed
range. Its state is a slice snapshot, the ordered list of slot
snapshots paired with its length bound. The heap theorem establishes
the initial observation for every index and restores exactly the final
slot list while retaining the frame. No offset calculation divides
by a byte stride.

The old accessor ABI could return the address of a slice descriptor in
the callee's frame. A returned slice now carries the original data
pointer and length by value. All three backends use the target width
for the length. A generic result with a dynamically typed slice
element currently requires specialization. Ordinary sized loans still
return the place address.

The guarded cell test also exercises a forwarded shared and exclusive
range at offset one. It initializes the middle cell through the
returned slice and checks both neighbors. It calls the checked length
operation directly on a shared loan of zero-sized elements for an empty
range starting above 2^32 and a range of length 2^32 + 5. It ran
successfully under both specialization policies and both profiles on
all three backends. The harness supplies the storage after checking
the source clients. Separate negative tests reject the wrong identity,
a shifted interval, a mutable loan of a half share, an unproved order
of endpoints and stale evidence.

### Exact observations through a borrowed range

StorageRange now carries an ordered list of slot snapshots and a proof
that its length spans the interval. Both accessors relate each index of
the loan to that list. Release of the exclusive loan relates every
index of the final list to the corresponding returned slot. A separate
Lean proof establishes agreement for overlapping positive shares,
including two loans of one deed and cells at zero stride.

The source clients check a generic write, a shared read and a take at
a runtime index. The entry and return equations use snapshots even
when a payload's model omits data. The backend test exercises those
clients in the middle of a guarded array, then separately checks the
returned slice descriptor. The harness supplies storage after erasure.
This still leaves a real allocator and the public ownership contracts
to connect.

The proof search specializes the matching list equation and transports
evidence using equality elimination. Checking the source list before
trying to prove its index bound reduced one local run of the three
clients from 119 s to 6 s. These are focused development tests on a
shared host. They include elaboration and the kernel recheck.
Searching for proofs of deliberately false indexed postconditions
remains slow. The regression tests also challenge the kernel directly
by changing the contract under a fixed checked body. The sibling keeps
its own valid bound. Core rejects the write itself. Substitution of a
different payload fails when the result is checked.

### Taking a value out of an owned cell

The empty permission has one possible state at its indices. Its
agreement proof uses equality elimination on the record fields,
transporting the dependent proofs as the data changes. The kernel
checks the proof terms. A live cell retains the exact snapshot of its
payload. A proved equality of two full slot constructors gives
equality of their payloads by projection.

The checked generic round trip starts with an implicit `Uninit`,
writes a payload, records its exact snapshot in `PointsTo`, then
takes that payload and returns the empty permission. The backend
harness supplies the backing storage after erasure. The live record
is passed explicitly here. Linking the existing Lean agreement proof
to implicit live contracts is an [open decision](heap-deed-agreement.md).

Negative tests cover a half share, a different identity at the same
address, a stale claim of emptiness and a different result snapshot.
The focused development test including the new checks took 34.82 s
locally. The earlier, smaller version took 232.90 s before memoizing
failed comparisons inside one equality judgement. The cases and host
load differ. These figures measure checker work and include no
execution of the compiled Proverb client.

### Empty intervals and proof branches

`UninitRange` carries exclusive storage and an equation with a
logical repetition of the empty tag. A slot can itself be the payload,
so the outer tag matters. The generic agreement proof derives equal
lengths from the two span equations. It then transports the two empty
states to the same list. All of this code erases.

The source tests include zero and one slot, a zero-length interval at
a nonzero position, forwarding variable endpoints and passing integer
literals. Literal lookup reduces the model projection of a bounded
integer constant. Core still checks the argument and proof of fit.
A separate test checks both branches of a proof-valued `if`, including
a missing fact in each branch. The kernel checks the same Boolean
recursor used by logical values at the proposition's universe.

The six focused driver tests passed, including the guarded runtime
and reserve tests. The independent negative probes now use one
library check and require exactly the expected error for every probe.
The focused storage test took 13.90 s in a local development build.

### Moving the index proof into the library

An empty interval now admits a checked write at a variable index.
The caller supplies a bound and the canonical empty-list equation.
The library proves that the selected slot is empty. A private full
record admits a shared read given the index bound, with the exact
snapshot at that index as the result. T7 on the public type of
`Range.values` remains open.

The library proves the lookup rule for a mapped list by induction.
In the nonempty case it separates the head from positive indices.
It quantifies over the evidence that an index fits, so that rewriting
the index changes the proposition of the bound as well. The kernel
checks the resulting dependent functions. No additional axioms are
needed for the map or the selection of one element. Constructor
projection allows different proofs at the same list and index.
Changing the index fails, as does supplying emptiness from another
range.

The harness now uses the derived read and write. It checks that no
map or repetition function survives erasure, that the accessors have
just the pointer and index plus the payload for a write, and that a
take returns the value written. The input and output guards and the
slice descriptor checks are unchanged. It passes with specialization
and with sharing on C, LLVM and Cranelift, in both development and
release builds. The test supplies the allocation in erased code.

The driver accepts forwarding an immutable copy of a literal endpoint
and rejects a shifted interval with P0224. A proof of the first element
accepts a rewritten zero index. Replacing the equality or claiming that
the next element must equal the first fails with P0312. Two explicit
ill-typed applications of a lemma inside closures also failed, but
reported the generic P0900. A source diagnostic for that case remains
open.

The placement suite passed 3,200 runtime calls in this revision.
The separate release forwarding check compared 48 bodies with direct
controls across LLVM and Cranelift. All 48 matched byte for byte.
These are controls for structural conversion and erasure. They do
not measure the performance of an allocator or a complete vector.


### Shared and exclusive views of a full interval

The shared accessor derives every tag from the range's ordered
description. Each result element has exactly the stored snapshot.
The mutable accessor starts from exclusive storage and full tags.
At release each stored slot is Full with the final payload at that
index. A client checks a dynamic assignment through this slice.
Rebuilding the outer range record remains separate.

An annotated local proof closure in a runtime body can prove the
pointwise precondition. The elaborator records solutions under
binders while solving the holes. Previously a bound needed inside
another hole's proposition could disappear with that proposition.
Core checks the completed proof. A missing bound makes even a
reflexive indexed equality fail. A valid bound for a second slice
does not identify its payload. Both examples gave P0312. Removing
the exact snapshot specialization also made the positive view fail.

The source tests rejected a different observation index, a missing
bound, a fractional edit and a claimed final payload different from
the assignment. The driver ran 1,200 guarded cycles across two
erasure policies and development and release code on C, LLVM and
Cranelift. Each cycle reads through the returned shared descriptor,
writes through the exclusive view and takes the updated value.
The test supplies the backing array after erasure. It does not
exercise allocation or manufacture a source permission.

The 20 source-to-Core tests and eight focused driver tests passed.
The placement probes completed 3,200 runtime calls. All 48 release
comparisons of open, finish and the pair with direct controls on LLVM
and Cranelift matched byte for byte. The single-threaded interned
checker took 2.79 and 2.04 ms on small and 8.85 and 8.03 ms on long,
using the earlier comparison-cache build and this build in that
order. Concurrent jobs on this host and the gap between revisions
make these controls unsuitable for estimating a speedup. The programs
do not exercise the new proof closures.

### A heap permission in a runtime owner

The previous slice revision passed all 136 partial and replay tests.
With the new field path, a generic owner can store the pointer and its
permission in either order in the literal. A by-value binding can then
name each sibling independently. Core checks the permission against the
actual stored pointer at pack and recovers the same authority at take.
A shared or exclusive field loan uses the enclosing place and its normal
overlap checks. Overwriting the pointer alone fails with P0313. Two
identical addresses still do not establish identical cells.

At a concrete use of the generic type, the field needs the nominal type
identity in addition to its snapshot type. The reproducer specializing
the same generic constructor at u32 failed before that substitution and
passed after it. The model also checks that one owner's saved value
cannot establish a fact about another owner.

All 21 source tests, the unblessed type and typed-tree checks and nine
focused driver tests passed. The physical harness now packs the live
permission, takes it back under a new name and consumes it together with
the recovered pointer. It ran 1,200 guarded cycles on C, LLVM and
Cranelift, with both erasure policies in development and release.
Backing memory is supplied after erasure. Allocation and the vector
reservation API remain separate work.

### Permission indices in the type reference

The runtime-owner revision passed all 3,200 placement calls and all
48 release byte comparisons on LLVM and Cranelift. The CI type
comparison exposed missing coverage in the Lean source reference.
It now visits proof annotations on closures and value indices on
runtime structs, resolves named permission inputs and distinguishes
nominal receivers when a type argument is still open. A missing
associated item on a permission record gives P0203.

With the standard library at 24fa5fe7, `xtask lean-compare types
--verbose` compared all 891 programs on each of the two pointer
widths. It reported 46,406 types on each, 769 and 768 errors
respectively and zero disagreements. The tool still reports
unsupported functions within the corpus. This is a comparison
of the judgments it covers.

### Stored proofs and restoration

All 137 partial-value and replay tests passed on 24fa5fe7. With the
next changes a permission's snapshot type can depend on earlier
runtime fields. A range's length proof, for example, depends on the
two endpoints of that very owner. Core abstracts the fields when
forming the type and projects evidence at those same fields, even
under another binder. The driver accepted both the generic example
and its specialization. Substituting another field or another owner
failed with P0312.

An owned binding now saves the required indices before destructuring.
Taking a snapshot after destructuring was rejected by the whole-value
check, including in the existing renamed-seat test. Packing now uses
the same kernel conversion as passing a permission at a call. Before
that change the model rejected even a reducible expression for the
stored key. It now accepts the expression and still rejects a different
key. No equal-address shortcut or unchecked equation is involved.

The full Lean export of 882 cases matched the checked-in programs.
The two additional pack examples were generated with the same
fixture and listing exporters. The Lean build completed all 268 jobs.
All 13 Chapter 13 unit tests passed, including checking, printing and
round-tripping all 884 programs after updating the independent count.

### Checked spare intervals

The new private owner in `std::mem` consumes the real `UninitRange`.
It gives the caller a slot slice with the exact observations before
and after the loan. Cancelling requires evidence that the entire
interval is empty. Sealing a nonzero count retains the exact storage
and proves that the original length plus the count fits. The old
prefix and allocator stay with the caller for now.

The original 21 source-to-Core tests passed on the cancellation build.
The focused suite checked an indexed write, no-write abort, the new
commit body and five invalid transfers, then replayed the valid bodies
without proof search. Proof-field shorthand now retains the named
witness even when another proof could satisfy the field. The valid
and wrong-witness cases passed, as did the subsequent field read.
`cargo fmt --all --check` and workspace Clippy with warnings denied
passed after removing two needless borrows.

A separate indexed read experiment across a nested committed owner
exceeded 7 GB and was stopped. It is outside the library API here.
Keeping the owner linear does not by itself prove that a particular
payload is available or that the whole interval can be freed.
