# An erased heterogeneous ledger of memory permissions

- **Kind:** decision
- **Status:** open
- **Blocks:** implementing Access(d) and non-atomic shared ownership without a new trusted pool rule
- **Rules:** `types.logical`, `types.struct.dependent`, `types.class.logical`, `perm.fields`, `logic.fn.total`

## Question

Can checked library code represent a recursive logical collection whose
linear entries hide different payload types and value indices while owning
their real memory permissions? Permission fields and dependent value fields
settle only parts of this question. The intended use is the access ledger
in [threading](../design/threading.md).

An entry needs count-cell authority, a payload reserve fraction, allocation
and layout authority, and accounting evidence. The payload type can differ
between entries. A runtime handle supplies the pointer for an operation;
logic selects the matching entry and puts it back after runtime access.
The ledger itself must allocate no runtime nodes or dispatch table.

## Options

1. Admit the required recursive logical data and existential packaging as
   ordinary checked type/ownership machinery. State positivity, elimination,
   linearity, and erasure explicitly. Recommend this if a construction works.
2. Start with a homogeneous ledger or a finite logical sum. This limits
   composability but does not require a universal type package.
3. Admit a dedicated permission-container rule, with a separate model and
   trust entry, only if the existing mechanisms cannot express the result.
4. Keep payload authority in typed keyed cells. Admit temporary access to
   Cell<d, T> under the matching shared or exclusive Access(d) borrow, with
   first-order accounting kept separately. This avoids the heterogeneous
   payload collection but needs a Proverb-specific lifetime, fraction,
   reclamation, and soundness contract. It is not already a library theorem.

Compare options 1 and 4 before implementing general Rc. A package quantifying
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
