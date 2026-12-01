# `&mut` of a field of a whole struct

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C7 decision in the core-semantics review on 2026-12-01
- **Rules:** `core.check.call`

## Question

`&mut` of a field of a whole struct. `core.check.call` needs the
place passed by `&mut` to be whole and afterwards gives it a fresh content.
For `&mut v.len` with `v` whole, the content of `v` cannot be updated
without opening it. The model requires `unpack` first for `&mut` of a
field, and allows `&` of a field of a whole struct. The rule should say so.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 6).

## Decision

A mutable borrow of an independent field may leave its enclosing struct
whole. Afterwards, update the whole's symbolic content by replacing that
part with its new content, preserving the other parts. Compose this update
along a nested field path.

At every level of that path, if a sibling field's type mentions the field
the path goes through, open the struct at that level first. Elaboration
inserts the necessary `unpack`, records updated contents after the borrow,
and packs before that struct is next used as a whole. The place may remain
open while dependent fields and proofs are repaired. Shared field borrows
may leave a whole struct whole.

For example, mutating `Point.x` need not open `Point` when its fields are
independent. Mutating `ring.buf.len` must open `ring` when a sibling proof
has type `@(buf.len <= buf.cap)`, even if `Buf` itself has no dependent
fields.

This is a soundness requirement: proofs about old field contents must not
be silently treated as proofs about their new contents. Old proofs remain
valid for the old versions they describe. While open, retain actual field
types and versions; do not assume dependent invariants under current
sibling values. Whole-struct use requires those relationships to be
established again at `pack`, consistently with C6. Ordinary borrow
exclusivity still applies.

Opening, packing and symbolic content updates introduce no runtime copies
or ownership state. The deferred work in
[core-semantics-reconciliation](core-semantics-reconciliation.md) checks
consistency across the pipeline, including nested dependent fields.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, core revision

Decided: passing a part of a whole place by `&mut` leaves the place whole,
and its content afterwards is its old content with the part replaced
(`core.check.call.part`). A field that a sibling's type mentions is still
passed only after `unpack`.

### 2026-12-01, owner, core-semantics review (C7)

The owner accepted opening before mutable field borrows, while allowing
shared field borrows of whole structs. The owner emphasized stale proofs
as a soundness concern: neither old proofs used as facts about new values
nor whole-struct uses may bypass restoration of the affected invariants.
Record only now; defer implementation and validation to the section's end.

### 2026-12-01, owner, C7 refinement after reviewing PR #27

The owner accepted retaining whole structs for independent mutable field
borrows, while opening every enclosing level with affected dependent
siblings and preserving earlier facts at their old versions. This refines
the earlier blanket opening requirement; the stale-proof protection and
C6's invariant restoration requirements remain. The corresponding choice
is numbered C8 in [PR #27's record](https://github.com/nikhilgarg28/proverb/pull/27),
and C7 in this review's inventory. Record only; implementation remains
deferred.
