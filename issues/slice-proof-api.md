# Which logical operations should a captured slice expose?

- **Kind:** decision
- **Status:** open
- **Blocks:** common range proofs and snapshot receiver notation
- **Rules:** `logic.snapshot.sequence`, `std.logical.ranges`, `types.logical.snapshot.closed`, `logic.index.list`

## Question

[Draft RFC 0176](../design/rfcs/0176-slice-proofs.md) proposes two
independent changes. Should std expose the checked range lemmas? Should
a captured slice support the element list's logical operations directly?

I recommend both. The lemmas alone keep explicit `snapshots(snap!(s))`.
Receiver syntax alone leaves every copying loop to rebuild its range proof.
Returning models on snapshot indexing would lose information required by
exact storage contracts. Keep `snap!(s)[i]` exact and `s[i]` in a
proposition modeled. Keep the set of operations explicit so that another
import cannot introduce methods on a closed snapshot type.

## Log

### 2026-12-28, review of PR #952

The page, decoder and allocator examples exposed the same preservation
steps. The current compiler rejects `snap!(s).len()` with P0203.
