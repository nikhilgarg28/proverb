# What a loop's exits prove ([RFC 0040](../design/rfcs/0040-loop-exits.md))

2026-12-09

- `while h: c` names the condition: `@C` in the body, `@!C` in the loop's
  `else` block; a loop's names are never in scope after it
  (`ops.loop.named`).
- `while`, `while let`, `for` and `loop` take a `gives` of proofs and
  permissions, proved at every exit; a loop binds them like a call
  (`let r # (e) = loop ..;`), `break v # (p)` passes them, and an `else`
  block after a `while` or `for` body runs at the condition-false exit,
  giving the loop's value and entries (`ops.loop.gives`).
- `for x # (st) in &mut it` iterates a named iterator in place, so kept
  bindings can state facts about the loop's position; `st` names each
  step's `next` proof (`ops.for.place`). There is no loop-invariant
  construct: kept bindings serve.
