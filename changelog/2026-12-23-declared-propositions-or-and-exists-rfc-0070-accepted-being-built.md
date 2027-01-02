# Declared propositions, `Or` and `Exists` (RFC 0070, accepted, being built)

2026-12-23

- A `prop` with arms, recursive ones included, is a declaration of the logic
  that proofs are built for and matched on (`core.decl.prop`). A lemma may
  recurse on a smaller proof (`logic.fn.total.prop`).
- `Arm @ (h1, .., hn)` proves or names each part of an arm's condition
  (`logic.prop.build.parts`, `logic.prop.match.parts`).
- `p || q` is the library proposition `Or(p, q)`, split by a match on
  `Or::Left @ a` and `Or::Right @ b` (`logic.prop.or`). `Or` and `Exists`
  join the names of `mod.prelude`.
- A proposition refers to itself only as a whole part of a condition,
  possibly under `forall` or on the right of `==>` (`logic.prop.decl.recursive`).
