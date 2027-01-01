# One trusted declaration, in a shared and an exclusive form, views cells in a row as a slice, and `Vec` builds its slices on it

- **Aliases:** —
- **Date (UTC):** 2026-12-25 22:44Z
- **Rules or area:** `mem.trusted`, `ptr.borrow`, `std::vec`
- **Source:** the owner's pick on the card "Let std view a `Vec`'s elements as a slice through one trusted function?", instead of a proof in Core first or element access only
- **Serves:** —
- **Recorded in:** `range_slice` and `range_slice_mut` of `foundation::corp`, stated on a claim (`corp.claim`) where chapter 9 states them on `PointsTo`; the row `trusted.claim-access` of [TRUST.md](../TRUST.md)
- **Audit:** —
