# Range loops through `Range<T>`, and what an iterator keeps

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0041; removing the built-in range loop from the parser, type checking and elaboration; `for` over a range with proofs end to end
- **Rules:** `ops.range`, `gen.std.iter.within`, `logic.unfold.open`, `ops.for`, `ops.for.place`, `gen.std.iter`, `logic.fn.opaque`, `logic.unfold.scope`, `logic.unfold.dependencies`, `logic.unfold.privacy`, `gen.trait.contract`, `syntax.attr`; RFC 0018's table of language items

## Scope

On 2026-12-09 the owner decided to retire the built-in `for i in a..b`
(`ops.for`) in favour of the general path: `a..b` builds std's
`Range<T>`, and `for` steps it like any `Iterator`. He then agreed that
`Iterator` gains a member, `within`, that holds across all steps from a
loop's start, so a range loop's body still knows `a <= i < b`.
[RFC 0041](../design/rfcs/0041-range-loops.md) states the rules.

A review found that this fact cannot reach user code under RFC 0008: a
logic fn is opaque at calls, `unfold!` opens an implementation member only
inside that implementation and never across packages, the search never
opens a body, and the loop's `it₀` and `it` have no names for a user to
open anything with. R2 and R4 settle how the body becomes visible.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| R1 | Where does a range loop's `a <= i < b` come from? | (a) `Iterator::within(origin, now)` with laws `within_start` and `within_step`, no default, each implementation proving them; the loop knows `within(start, it)`; (b) only `step` facts: indexing loops need a named range and a hand-written fact | (a), agreed by the owner on 2026-12-09 |
| R2 | How does user code see what `Range::step` and `Range::within` say? | (a) opt-in `#[open]` on the defining logic fn (free, inherent or implementation member): its call equals its body wherever visible and selected, helpers stay opaque, generic code stays opaque; (b) every trait implementation member opens at concrete types (the first draft; reverses RFC 0008 for all code); (c) `#[open]` on the trait's member declaration, for every implementation; (d) std exports `_eq` lemmas (unusable: the loop's iterators have no names) | (a), like Verus's `open spec fn` |
| R3 | Which types iterate as ranges? | (a) every integer type, signed included, counting up by one; (b) unsigned types only (RFC 0040's example) | (a) |
| R4 | How far does an open body reach? | (a) every package that sees the fn: the body is part of its signature, and an edit re-checks clients; (b) only the defining package, so std's `Range` facts would not reach users | (a): (b) does not meet the goal |

## Log

### 2026-12-09, std thread

Opened with RFC 0041 after the owner's decisions on retiring `ops.for`
(18:44Z) and on `within` (19:04Z). `Iterator::step` and `Range<T>` with an
`Iterator` for each integer type are built on the std branch (PR #144,
ccaec876), without `within`.

### 2026-12-09, std thread, review

A fresh review found the first draft's opening rule (every implementation
member at concrete types) unsound against RFC 0008's guarantees (no
implicit opening, no opening across packages) and not opt-in. Replaced it
with `#[open]` (R2 (a)) and added R4. Also from the review: `it₁`
defined for each loop form, the soundness argument and `continue`
stated, names kept inside the loop as RFC 0040 revised them, the other
range forms given their meanings, the `ops.for` example's overflow
dependency on RFC 0003 stated, and boundary examples added (helper
opaque, non-open member opaque, generic opaque, other package open and
closed).
