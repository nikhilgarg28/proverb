# Range loops through `Range<T>`, and what an iterator keeps

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0041; removing the built-in range loop from the parser, type checking and elaboration; `for` over a range with proofs end to end
- **Rules:** `ops.range`, `gen.std.iter.within`, `logic.unfold.lookup`, `ops.for`, `ops.for.place`, `gen.std.iter`

## Scope

On 2026-12-09 the owner decided to retire the built-in `for i in a..b`
(`ops.for`) in favour of the general path: `a..b` builds std's
`Range<T>`, and `for` steps it like any `Iterator`. He then agreed that
`Iterator` gains a member, `within`, that holds across all steps from a
loop's start, so a range loop's body still knows `a <= i < b`.
[RFC 0041](../design/rfcs/0041-range-loops.md) states the rules.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| R1 | Where does a range loop's `a <= i < b` come from? | (a) `Iterator::within(origin, now)` with laws `within_start` and `within_step`, no default, each implementation proving them; the loop knows `within(start, it)`; (b) only `step` facts: indexing loops need a named range and a hand-written invariant | (a), agreed by the owner on 2026-12-09 |
| R2 | How does user code see what `Range::step` and `Range::within` say? | (a) a trait implementation's logic member opens wherever it is visible and resolves at concrete types to that implementation (revising `logic.unfold.lookup`); helpers stay opaque; (b) std exports `_eq` lemmas, applied by hand; (c) only std's language-item implementations open | (a) |
| R3 | Which types iterate as ranges? | (a) every integer type, signed included, counting up by one; (b) unsigned types only (RFC 0040's example) | (a) |

## Log

### 2026-12-09, std thread

Opened with RFC 0041 after the owner's decisions on retiring `ops.for`
(18:44Z) and on `within` (19:04Z). `Iterator::step` and `Range<T>` with an
`Iterator` for each integer type are built on the std branch (PR #144,
ccaec876), without `within`.
