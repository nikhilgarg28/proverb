# Overflow modes of primitive operations in the runtime IR

- **Kind:** decision
- **Status:** open
- **Blocks:** erasure of calls of primitive operations (`core.check.intrinsic`)
- **Rules:** `core.check.intrinsic`

## Question

Chapter 13 marks a primitive operation by kind: arithmetic, comparison,
not, negation and integer conversion, each arithmetic one `checked`,
`proved` or `wrapping`. The runtime IR has only checked arithmetic, `==`,
`!=` and `<`. How does the IR carry the rest?

## Options

**A. A mode on each IR operation (recommended).** The IR's primitive
operation carries checked, proved or wrapping. Checked aborts on a result
it cannot represent, as today; proved emits the bare machine operation with
no test, since Core holds a proof that the case does not happen; wrapping
gives the result modulo `2^width`. The IR gains `<=`, `>`, `>=`, not,
negation and integer conversion. All three backends, the verifier and the
Lean IR interpreter follow.

**B. Proved lowers as checked.** The IR keeps checked arithmetic and adds
wrapping forms and the missing operations. A proof never removes a run-time
test: a smaller change, and slower code.

## Log

### 2026-12-09, PR #132
Raised by the erasure thread when chapter 13 Core gained primitive-operation
kinds.

### 2026-12-09, PR #132
The owner chose A: each IR primitive operation carries checked, proved or
wrapping, and proved emits the machine operation with no test. The issue
stays open until the IR, the backends and the Lean models implement it.
