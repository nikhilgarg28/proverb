# Admit the concurrent ownership and invariant boundary

- **Kind:** decision
- **Status:** open
- **Blocks:** trusted thread and atomic primitives, shared locks/counts, and fiber integration
- **Rules:** `perm.rules`, `mem.cell.owns`, `mem.alloc.guarantees`, `static.mut.acquire`, `static.mut.release`, `mod.std.trusted`

## Question

Which semantic interpretation and trust assumptions admit the proposed
threading model? Its contracts must account for multiple
threads, ownership in transit, real synchronization, shared invariants,
and retirement. Sequential token validity alone is insufficient.

The full contract proposal is in [threading](../design/threading.md).

## Proposed policy

- Separate erased Access(d) from AllocId and runtime allocation. Use
  operation authority rather than built-in Send/Sync classifications.
- Start with SC interleaving and race freedom. Specify the backend
  connection and native-thread synchronization; weaker orders are separate.
- Open shared invariants only in erased proof arguments of admitted
  runtime atomic operations. No logic-level operation opens one.
- Keep fiber execution on its creating thread. Handles may travel;
  off-thread resume aborts before switching, using non-reusable owner
  identities. Resume exclusion remains an independent obligation.
- Require an explicit leak capability for unscoped ownership that permits
  abandoned cycles. Ordinary scoped roots and borrowed-storage safety may
  not be erased by this exception.
- Require allocator identity and a usable allocator capability for storage
  reclamation. No implicit allocator is available to Drop or final release.

## Invariant interpretation

Recommend investigating a restricted syntax of resource-owning bodies and
protocol states. Define its interpretation and accepted nesting/recursive
cases before admitting generic shared graphs. Ownership of a type can
itself refer to an invariant, so using that phrase is not a solution to
circularity.

Alternatives include a stratified model with explicit expressiveness limits
or a more general guarded semantic construction. No option is selected as
a proved rule here. Creation, branch-specific atomic transitions, liveness,
and retirement must be specified together; a duplicable invariant name
cannot justify access to reclaimed storage.

## Admission and tests

Choose which primitive contracts are initially assumed and which are proved,
with exact trust-inventory entries. Litmus/model tests support but do not
replace those arguments. No trusted declaration is added by this proposal.

The leak boundary must say which obligations can be deliberately abandoned
and demonstrate that it cannot free still-accessible borrowed storage or
hide a pinned scope root. A runtime registry or bulk allocator does not by
itself discharge arbitrary linear payloads.

Audit static mut and every foreign import for hidden concurrent state,
reentrancy, result lifetime, and error capture. Prove each wait/wake adapter's
memory/liveness contract, including any permission-free late wake behavior.

## Log

### 2026-12-01, threading proposal

Recorded policy recommendations and semantic admission questions explicitly,
without changing the trust inventory or accepting the full model.
