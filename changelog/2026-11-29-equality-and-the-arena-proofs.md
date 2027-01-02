# Equality and the arena proofs

2026-11-29

- Equalities are used through four library lemmas, and a `match` on a
  logical variable refines the goal and the facts in scope. Before, the
  specification gave no way to use a proved equality. (`logic.eq.use`,
  `logic.match.refine`)
- `rewrite t => u;` makes the checker compare modulo an equality or an
  equivalence to the end of the block; its proof follows `using`.
  `prove(P)` is an expression, and `by` after it gives the proof or names
  a procedure. (`logic.prove`, `logic.rewrite`)
- The arena has a model, a map from live keys to values, and `insert`,
  `get` and `remove` state their results against it. Its proofs are
  written out except associativity of the resource.
  (`examples/arena.prvb`)
- `drop` in the core is defined for `Discard` types only, and a type
  parameter is never plain. (`core.ctx.drop`)
- The `aligned_alloc` declaration is the C17 one; a C17 library is
  required. (`mem.alloc.sys`)
