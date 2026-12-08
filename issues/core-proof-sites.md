# Proofs at each site or one certificate per body

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's decision in the project thread on 2026-12-08: option 1
- **Blocks:** [core-conformance](core-conformance.md), step 3
- **Rules:** `core.syntax.statements`, `core.check.join`, `core.check.loop`, `core.sound.kernel`

## Question

Chapter 13 puts proofs where they are used. A `return`, `jump`, `continue`
or `break` carries the proof terms of its logical results, a call's `needs`
proofs are terms at the call, and a hole is resolved during elaboration
(`elab.hole`). The core has no holes and no search (`core.syntax.none`).

The compiler and the Lean model do something else. They derive one
obligation from a whole function body and check a single certificate term
against it (`TypedPostcondition` in `compiler/crates/core/src/syntax.rs`).
Loop bodies go through a separate generator. Alongside this, an untyped
search inside the core checker still proves `Prove` statements and
arithmetic contracts.

Should the implementation follow chapter 13, or should the specification
change to whole-body certificates?

## What it blocks

Step 3 of [core-conformance](core-conformance.md): the single
proof-checking path and the removal of the second proof system.

## Options

1. **Follow chapter 13: a proof term at each site (recommended).** Each
   check is local to a statement. This keeps the core checker one pass over
   items in parallel (`design/performance.md`) and lets one changed body be
   rechecked alone. It matches the written semantics and needs no RFC.
   Elaboration's search produces the terms. The whole-body generator, the
   loop generator and the in-core search are removed.
2. **Change the specification to whole-body certificates.** This keeps the
   present code. Its costs: an RFC, two generators to keep in agreement,
   checking that is not local to a statement, and a rewrite of
   `core.check.join` and `core.check.loop`.
3. **Keep both.** This is the present state. The audit found contracts whose
   meaning depends on which path their written form selects.

## Log

### 2026-12-08, audit of the compiler foundations

Raised by the read-only audit on main at 715732c2, findings 4 and 5.

### 2026-12-08, owner, project thread

The owner chose option 1: proofs at each exit, as chapter 13 has them. The
whole-body certificates, the separate loop generator and the in-core search
are to be removed by [core-conformance](core-conformance.md). No rule
changes.
