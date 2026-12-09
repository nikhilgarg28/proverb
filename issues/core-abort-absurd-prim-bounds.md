# Core forms for abort, a proof of False and proved-primitive obligations

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner accepted RFC 0038, 2026-12-09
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

### 2026-12-09, owner accepts

Nikhil accepted RFC 0038 as proposed (C1 and C2). The kernel prelude gap
for signed `+ - *`, `<<` and conversions from signed types stays open as
implementation work.

### 2026-12-09, ql41c5

Gap closed. The kernel prelude has `Int.le`, `Int.lt`, `Int.neg`,
`Int.add`, `Int.sub`, `Int.mul` and `pow2` as computing definitions
(`lean/Proverb/CoreSpec/Integers.lean`, exported in `prelude.json`).
`Kernel.primBound` and `check::prim_bound` state the obligations of signed
`+ - *`, `<<` on both signednesses and conversions from signed types, as
spec `core.check.prim` now lists them. Each has an accepting and a
wrong-proposition rejecting case in `KernelLitmus.primCases`. A proved
operation that owes nothing is rejected with "the operation owes nothing
to prove, so it is not written proved".
