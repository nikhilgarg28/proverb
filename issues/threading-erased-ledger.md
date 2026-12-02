# Typed storage behind access groups and atomic invariants

- **Kind:** decision
- **Status:** open
- **Blocks:** representation of shared storage authority; a checked ledger or an admitted typed-store rule
- **Rules:** `types.logical`, `types.struct.dependent`, `types.class.logical`, `perm.fields`, `logic.fn.total`, `mem.cell.owns`, `mem.lend`

## Question

Should access groups and atomic invariants share an interpreted typed
storage representation, or should their real memory authority be held in
checked logical collections? The latter still needs a recursive linear
collection hiding different payload types and value indices; permission
fields and dependent value fields settle only parts of that construction.

The common representation and separate access protocols are set out in
[threading study](../design/threading.md#one-storage-representation-distinct-protocols).

An entry needs count-cell authority, a payload reserve fraction, allocation
and layout authority, and accounting evidence. The payload type can differ
between entries. A runtime handle supplies the pointer for an operation;
logic selects the matching entry and puts it back after runtime access.
The ledger itself must allocate no runtime nodes or dispatch table.

## Options

1. Admit the required recursive logical data and existential packaging as
   ordinary checked type/ownership machinery. State positivity, elimination,
   linearity, and erasure explicitly. Retain as an alternative or a later
   discharge experiment if a construction works.
2. Start with a homogeneous ledger or a finite logical sum. This limits
   composability but does not require a universal type package.
3. Admit a dedicated permission-container rule, with a separate model and
   trust entry, only if the existing mechanisms cannot express the result.
4. Model a common typed deposit/lease/retirement store. T and the logical
   cell identity remain at its handle; actual authority resides in the
   interpreted store. AccessCell<d, T> leases use the matching Access borrow;
   atomic-backed leases use an outcome-specific atomic protocol. Recommend
   specifying this candidate first. It avoids a heterogeneous source-level
   payload collection, but still needs a Proverb-specific lifetime, fraction,
   recursive-ownership, reclamation, and soundness argument.

The representation is a common decision, not two independent stores by
default. [Atomic admission](threading-concurrent-admission.md) separately
specifies its opening/proof-step mechanism; a general logic-only withdrawal
must not be exposed by unifying representation. Before implementing general
Rc, compare the cost of options 1 and 4. A package quantifying
over arbitrary payload types may require universe stratification or a
guarded interpretation; dependent value fields alone do not settle that.
This is an expressiveness concern to model, not a proved impossibility.

Do not infer an existential type field from an existential value index.
A closed sum of u8/u32 entries is a useful probe, not an implementation of
an extensible ledger for arbitrary T. A proof or Snap of a permission cannot
stand in for the permission itself.

## Probes

The files in [design/threading-ledger](../design/threading-ledger/README.md)
are reproducible open design probes, not registered corpus expectations:

- one logical entry owning a dependent memory permission;
- a recursive linear logical list of those entries;
- a closed sum of entries for different payload types;
- moving an entry out of a mutable ledger and restoring it;
- attempted duplication of a permission-bearing entry.
- recursive extraction by a hidden address/index with a membership proof,
  explicit unpacking to the indexed permission, and reinsertion.

There is deliberately no invented `exists<T>` source syntax in the corpus.
The general type package remains a question for this issue after the closed
sum baseline. The declaration and the extraction/reconstruction operations
must both be tested. Accounting-fragment membership and a complete
clone/release protocol are subsequent obligations. The baseline field/list
probes mostly measure frontend coverage of intended existing mechanisms;
they do not decide arbitrary type hiding. Every Access identity must be
fresh and exclusive; ordinary retirement consumes only an empty ledger.
Entries are explicit collection data, not implicit type-lookup candidates.

Distinguish parsing, frontend type checking, core elaboration, Lean-model
coverage, and erasure. Unsupported compiler code is not a semantic
rejection; a typecheck pass is not a permission-conservation proof.

## Observed compiler boundary

At e52f619a6f7aa5f1d37e1db10ad22f0a3b7adf7b, all five corrected probes
parse and typecheck. Full `proverb check` reports P0300 for unsupported
logical/permission fields, logic functions, and generic payloads. The
duplication probe also passes type-only checking; its intended negative
verdict is not established. None reaches a complete checked core program.

The proposal keeps the probes alongside the design because the corpus's
elaboration snapshot records every source file, even open ones. Registering
them also requires a compiler-side snapshot update, which the design/build
PR guard excludes from this design-only change. Promote the probes with
their appropriate expectations and snapshot changes in coordinated work.

## Log

### 2026-12-01, threading proposal

Recorded the precise representation question before treating Access(d) as
a library construction. Added open design probes and the proposed full
model, with the observed frontend/elaboration boundary above.

### 2026-12-01, threading review

Added typed keyed storage as an alternative, the universe/recursive-type
question, and a recursive selection/unpack/restore probe. Separated compiler
coverage from design evidence. Tracked the corpus-registration conflict in
[design-litmus-registration](design-litmus-registration.md).
At compiler/model revision 80e91fb, all six probes parse and typecheck; all
full checks stop at P0300. The new selection probe is not a checked proof.

### 2026-12-01, storage and owner-lifetime review

Broadened the representation question to the common typed store suggested
by the review. Kept atomic opening as a distinct protocol obligation, the
checked ledger as an alternative, and all recorded probe results unchanged.
