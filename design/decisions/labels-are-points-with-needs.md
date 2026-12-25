# A label is a point with an optional `needs`, a loop or block has an optional `gives`, and asm labels follow the same rules

- **Aliases:** —
- **Date (UTC):** 2026-12-25 03:48Z, 04:00Z
- **Rules or area:** `ops.label.needs`, `ops.block.gives`, `ops.loop.label.unused` (proposed), `asm.label`, `logic.kept`
- **Source:** the owner: "Can we make them more similar except what kind of jumps are allowed? For instance what if we gave optional needs to both? What if labels being unused was error or warning in both etc" and "If different I can imagine label getting optional needs and block/loop getting gives? Asm labels don’t have blocks hence no gives"; then "This looks okay to me especially if labels can go to arbitrary blocks", to an answer with these rules and a warning for an unused label in both; then "Yep - needs should take dependent tuple of fungible types (not just proofs)"
- **Serves:** —
- **Recorded in:** RFC 0097, draft; [loop-labels](../../issues/loop-labels.md)
- **Audit:** It reopens [no-loop-invariant-construct](no-loop-invariant-construct.md). The owner was told so before the answer of 03:48Z.
