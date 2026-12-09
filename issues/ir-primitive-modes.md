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

### 2026-12-09, PR #132 (semantics being built)
`core.check.prim` fixes checked (the mathematical result, or abort) and
the enum's doc fixes wrapping (modulo `2^width`). The build fills the gaps
as follows, the least committal reading; the owner may change any of them:

| | Checked | Wrapping | Proved |
|---|---|---|---|
| `+ - *`, negation | abort unless the result fits | modulo `2^width` | the machine operation |
| `/ %` | abort on zero, and on a quotient that does not fit (`MIN / -1`) | abort on zero; otherwise modulo `2^width` | the machine operation |
| `<<` by `b` | abort unless `a * 2^b` fits (any `b`) | `a * 2^b` modulo `2^width`, so `0` once `b >= width` | the machine operation |
| `>>` by `b` | `floor(a / 2^b)`; never aborts, `0` or `-1` once `b >= width` | the same | the same |
| conversion | abort unless the value fits | modulo `2^width` | the machine operation |

A proved operation's proof says the checked one would not abort, so the
backend emits whatever is cheapest and correct for those inputs. Open for
the owner: P1, whether wrapping `/` and `%` by zero abort (as above) or
need a proof; P2, whether `<<` and `>>` by `b >= width` should instead be
rejected by the checker unless proved.

The old pipeline's operations map to these without losing a test: `+ - *
/ %` and `>>` to checked, `<<` to wrapping (it truncated).

### 2026-12-09, Core thread
The Core thread proposes Rust's semantics throughout. That agrees with the
table above on division, negation and conversion. On shifts it differs:
checked `<<` and `>>` abort iff `b >= width` (so checked `<<` may lose
bits: its result is not the mathematical one that `core.check.prim`
promises), and wrapping shifts mask the amount (`b mod width`) instead of
reducing `a * 2^b` modulo `2^width`. A proved shift needs `b < width`.
Put to the owner as one question: shifts by the specification's
mathematical reading (above), or by Rust's.

### 2026-12-09, PR #132 (built, except shifts)
Built as the table says for everything but shifts. The IR's `Prim` carries
`Overflow::{Checked, Proved, Wrapping}`, and the IR gained `<=`, `>`, `>=`,
`Not`, `Neg(mode)` and `Convert(mode, to)`; the verifier, C, Cranelift and
LLVM implement them (LLVM's proved `+ - *` carry `nsw`/`nuw`). Chapter 13
erasure lowers a call of a primitive operation to the operation; such a
function is never an instance or a function value. The Lean side states the
arithmetic once (`CoreSpec/Prim.lean`) for both interpreters, and
`CoreSpec/PrimRunLitmus.lean` adds 43 runnable programs at the edges of each
mode to `litmus-chapter13/`; `diff-run --core` agrees on all 91 runnable
programs across the Lean Core run, the Lean IR run, C, Cranelift and LLVM,
and `lean-compare erase` on all 104 programs. Shifts stay in their one old
form (count `u32`) and chapter 13 erasure reports a shift as not supported
until the shift question is answered. The issue stays open for that.
