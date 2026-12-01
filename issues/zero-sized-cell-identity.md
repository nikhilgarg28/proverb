# Identity and ownership of zero-sized memory cells

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C16a decision in the core-semantics review on 2026-12-01
- **Blocks:** completing C16's zero-sized layout semantics and the core-semantics section's pull request
- **Rules:** `mem.model`, `mem.layout`, `mem.tokens`, `mem.frac`, `mem.empty`, `mem.retype`, `mem.lend`

## Question

C16 chooses size zero and alignment one for empty runtime values. How are
distinct zero-sized cells identified by pointers and memory permissions?

`Addr` currently consists of a block and a byte offset. Cell `i` starts
at `i * size_of<T>()`, and `PointsTo<T>(a, frac)` identifies a cell by
address. With zero stride, adjacent elements share a byte address. Two
empty `!Discard` tickets, or two values holding different erased
permissions, must nevertheless remain distinct owned values. Equality of
their byte addresses must not collapse their ownership or allow either
one to be taken twice.

Retyping also needs an explicit rule: a zero-cell byte range is available
from nothing, while `as_cells<T>(p, n)` currently turns `n * size_of<T>()`
bytes into `n` cells. For zero-sized `T`, byte ownership alone cannot
identify a particular collection of logical slots or justify duplicate
authority over already initialized slots.

## Options

1. Separate logical cell identity from physical byte address. Track a
   logical origin and slot/path in the pointer and permission model,
   erased at runtime. Distinct slots may share a byte address. Define
   creation, offset, casts, ranges, retyping and lending consistently so
   equal physical addresses do not exchange ownership of distinct slots.
   This preserves generic memory APIs and zero payload storage, but
   requires a broader memory-model and contract revision.
2. Restrict the current address-based raw-cell APIs to positive-sized
   types. Handle zero-sized values through places and separate storage
   APIs. This keeps more of the current raw memory model, but complicates
   generic containers and means APIs such as `with_cell` do not uniformly
   support all types.

## Decision

Choose option 1: separate logical cell identity from physical byte
address, with an erased logical origin and slot/path in the pointer and
permission model. Distinct slots may share a byte address without sharing
their ownership. Copies of a pointer preserve its logical identity, and
distinct elements retain distinct identities. Introduce no runtime
identity counter, extra pointer word or per-element byte solely to
distinguish empty slots.

Creation, offset, casts, ranges, retyping and lending must preserve the
relationship between logical cells, physical storage and ownership.
An identity by itself is not an ownership permission, and choosing a new
label cannot authorize aliasing existing storage or duplicating a live
cell's authority. This extends generic memory APIs to zero-sized types;
it does not restrict them to positive-sized types.

Reconcile the representation and contracts through
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Accepted identity-creation mechanism

An unspecified `Nat` result alone does not establish freshness: returning
zero on every call satisfies such a signature. A pure zero-argument
`logic fn` would in fact have equal results by `logic.fn.kinds`.

Build the identity-creation mechanism as an erased library resource step
over the existing `Create` rule in `perm.rules`, which promises a fresh
opaque `Loc<R>` and a token for it. Create one logical origin for a new
storage region together with its ownership permission; identify its cells
by that origin and their index/path rather than minting an unrelated
identity for every element. Expose opaque logical identities rather than
depending on a public numerical encoding.

Freshness is guaranteed by the resource-step semantics and contracts,
with corresponding Lean obligations, not by fresh variable names or a
proof of the exact number returned. A counter may supply fresh origins
in the ghost model, but no identity counter, allocation or additional
pointer word is introduced in generated code. Identity creation must
preserve the ownership conditions for storage; a fresh label alone never
authorizes access to existing storage.

This reuses the existing trusted rule rather than adding a new primitive
for an unconstrained `Nat`. The wrapper's spelling and concrete encoding
are implementation details within these requirements. Reusing `Create`
does not by itself prove the revised memory model sound: the existing
ledger proof checks creation at an empty location, so historical
freshness and memory provenance must be verified explicitly during
reconciliation rather than inferred from that proof.

## Log

### 2026-12-01, C16 follow-up during the core-semantics review

Raised after the owner chose genuine zero-sized values. Inspection of
`mem.model`, `mem.layout`, `mem.frac` and `mem.retype` exposed the remaining
identity and authority question. Record it as C16a and resolve it before
treating the section's design as complete; implementation stays deferred.

### 2026-12-01, owner, core-semantics review (C16a)

The owner accepted option A/1, erased logical cell identity independent
of physical address, and asked whether a previously discussed
`mint() -> Nat` with no result proof could provide it. Record the identity
choice; distinguish the remaining API discussion from the accepted
semantic requirements. Implementation and validation remain deferred.

### 2026-12-01, owner, C16a identity-creation mechanism

The owner accepted the recommended erased library resource step built on
`Create`: an opaque fresh origin plus ownership, with indexed/path-based
cell identities and no generated runtime ID machinery. No separate
unconstrained `mint() -> Nat` primitive is needed. This completes the
core-semantics section's interactive decisions; implementation and
validation remain in the reconciliation task.
