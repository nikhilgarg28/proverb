# Connecting borrowed heap deeds to the agreement proof

- **Kind:** decision
- **Status:** open
- **Blocks:** implicit PointsTo and Range contracts in the memory library
- **Rules:** `perm.rules.validate-two.borrowed`, `perm.invariant`, `fn.contract.fungible`, `mem.trusted`

## Question

Should the trust record allow two private erased operations on sealed
heap deeds to expose the agreement theorems proved in Lean?

An empty cell has one possible state. The library can prove equality of
two `Uninit` snapshots from their fields. Two `PointsTo` records have a
payload as well. Their payloads agree because the two observations are
visible in one valid heap ledger. The fields alone cannot prove that.
The same issue arises for two initialized ranges.

The proof of this fact lives in `Proverb/HeapCharter.lean`. The small
proof kernel checks explicit terms. It has no general rule for importing
a Lean metatheorem about the current ledger. The existing borrowed
Validate-two step applies to generic Deeds with distinct stakes. An
arbitrary user charter need not establish agreement, and two shared
loans can name the very same deed.

## Options

1. Expose erasing, library-private validation of two borrowed heap deeds
   and of two borrowed heap range deeds. Require the same nominal type,
   cell identity and address, or the same origin, base and interval.
   Each share must be positive. Return only equality of the exact
   observations. The steps cannot create or update authority, infer
   identity from an address, or validate a sum of two possibly aliased
   fractions. Check the signatures against the sealed representations,
   maintain the Lean theorems and negative cases, and record the link
   as trusted. Keep the Fungible implementations as checked bodies.
2. Express a concrete common heap charter, deed interpretation and its
   agreement proof inside the source proof language. Extend the proof
   representation as needed to describe the heterogeneous heap and its
   invariant. Keep the permissions explicit while doing so.

I recommend the first option for these two observations. This adds a
specific assumption about matching the Lean model to the sealed library
representation. It grants no general equality rule, memory operation,
or authority to reinterpret a cell.

## Log

### 2026-12-13, PR #233

Raised while connecting the typed storage accessors to the public
permission contracts. The shared read and the consuming take can be
checked with an explicit live permission independently of this decision.
