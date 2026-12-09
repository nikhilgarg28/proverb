# Core forms for abort, a proof of False and proved-primitive obligations

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0038; `abort()` and `unreachable(p)` in elaboration
- **Rules:** `core.check.abort`, `core.check.absurd`, `core.check.prim`

## Scope

RFC 0003 makes `abort` need `&Abort` (`ops.abort.authority`) and makes
primitive arithmetic proved (`ops.no-test`). RFC 0036 states the exact
proposition each proved primitive owes (`ops.by.prop`). The core needs a
statement form for each, and the core checker must check the proof a
proved primitive takes against that proposition rather than trust the
type elaboration declares. [RFC 0038](../design/rfcs/0038-core-abort-absurd-prim-bounds.md)
proposes them.

## Decision

C1: `abort &k` borrows a root permission `Abort`; `absurd t` ends a path
with `t : @False`, the core form of `unreachable(p)` (owner, 2026-12-09
08:28Z: `unreachable(p)` takes a proof of `False` and acts like `!`).
Recommendation: accept.

C2: the core computes a proved primitive's obligation from its operation
and operand types and checks the declared proof parameter against it up
to conversion; operations whose obligation needs `Int` order or `pow2` are
rejected until the kernel's prelude has them. Recommendation: accept.

## Log

### 2026-12-09, q5jiel

Built in the Lean model and the Rust core checker ahead of the record:
`abort &k` and `absurd t` in ec00e65b, the obligation check in 79fff245. Gap: signed `+`, `-`, `*`, `<<` and
conversions from signed types are rejected by the core checker until the
kernel's prelude has `Int` order and arithmetic and `pow2`.
