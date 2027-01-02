# Type, expression and numeric decisions (RFC 0005)

2026-12-02

- Specify conditional aggregate, Boolean and runtime-address comparisons,
  with checked generated tuple implementations and no fixed arity cap.
- Require explicit struct fields and explicit discarding of non-unit
  statement results; preserve linear obligations and lexical pattern borrows.
- Specify one parent hold and complete checked restoration for multiple
  accessor places, including dependent invariants and nested holds.
- Use selected-target usize/isize widths consistently in snapshots, proofs,
  caches and concrete-width emitted code without merging source types.
- Align logical and runtime signed division with truncation toward zero;
  use separate Euclidean normalization for signed wrapping. Require proof
  excluding runtime MIN%-1, even for constant operands.
- Reject bare unsigned negation; omit saturating shifts; define count-based
  retained shifts, total zero counts, signed truncate, rotations and bytes.
- Preserve the existing cast/arithmetic baseline pending RFC 0003's separate
  assurance change. No new trusted rule or implementation is introduced.
