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

- [x] Check the standard slot, identity, fixed tuple and array cases and
  designated product companions in checked source.
- [x] Derive generic named products with nested companions in the same
  file, preserving type arguments and private fields. Test local aliases,
  public conversions across modules and the opaque leaf default.
- [x] Expand public companions for qualified fields from child module
  files. Verify nested generic products, missing writes and a private
  field after reloading the same package.
- [ ] Generalize nested shapes through imports, parameterized aliases
  and dependent generic uses.
- [ ] Exercise the relation through generic calls and the associated
  type of every Partible implementation.
- [x] Compare release objects against direct scalar, record and array
  controls on LLVM and Cranelift with `perf/partial/forward.py`.
- [x] Compare open and finish separately for slots and products. Include
  generic specialization, a zero-length array and an eight-element array.
- [x] Compare a 128-byte array with its direct control, including
  the target and position of the native bulk copy.
- [x] Check an array finish after a loop against a direct control on
  LLVM and Cranelift. Retain separate storage on later mutation.
- [ ] Verify shared generic bodies and callers that
  cannot share a stack slot.

### Ownership and loans

- [x] Construct, take, open and finish fixed non-Copy arrays without
  duplication. Run a linear swap on all three backends in both profiles.
- [x] Prove empty cleanup for fixed nested arrays and zero-sized slots.
  Reject loss of a live payload and an index move in a handwritten body.
- [ ] Extend recursive empty disposal to arbitrary lengths, overwritten
  subobjects and dependent generic representations. Retain all independent
  destruction and linear obligations.
- [ ] Support same-mode loans through full products, arrays and slices.
  Restore the final payload and retain the identity of every slot.
  Reject holes, aliasing and weakening a mutable view.

### Generic filling

- [ ] Carry const lengths through Chapter 13 checking and erasure.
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
- [ ] Check a single in-place Filling implementation with a quantified
  full prefix and empty suffix across lengths, including zero.

### Storage, vectors and measurements

- [ ] Implement RFC 0076 with preserved cell identities, fractions and
  snapshots. Exercise init, take and retyping under exclusive ownership.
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
reports P0312 in the Chapter 13 compiler.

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
