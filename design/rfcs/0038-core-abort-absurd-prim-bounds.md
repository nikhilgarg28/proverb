# RFC 0038: Core forms for abort, a proof of False and primitive obligations

- **Status:** accepted
- **Issue:** issues/core-abort-absurd-prim-bounds.md
- **Supersedes:** none

## Summary

Three core rules that carry accepted source rules into the core
(chapter 13). `abort &k` aborts with a borrowed root permission `Abort`
(RFC 0003, `ops.abort.authority`). `absurd t` ends a path with a proof of
`False`; it is what `unreachable(p)` and a loop no `break` leaves lower
to. A proved primitive's proof parameter must have exactly the obligation
of `ops.by.prop` (RFC 0036), which the core computes itself. No source
syntax changes. All three are built in the Lean model and the Rust core
checker on PR #126 and run in the chapter 13 corpus (266 programs).

## Motivation

Without `abort &k`, the core had a bare `abort` that anything could reach,
which RFC 0003 forbids. Without `absurd`, a dead end (the leaf of an
exhaustive match, a loop that never exits) could only be written as an
abort, which needs `&Abort` a function may not have. And a proved
primitive took a proof of whatever type elaboration wrote, so a wrong
declaration would let `a + b` be proved by `True`.

## Design

`abort &k` requires `k` in `L` with the root type `Abort`, not held by
`&mut`; `k` is borrowed, not consumed. A permission of another type, even
`Heap`, is rejected.

`absurd t` requires `t : @False` by the kernel and ends the path like a
result of type `!`. Nothing is compiled for it. A loop that no `break`
leaves has an exit parameter `@False`, so the statement after it is
`absurd` of that parameter.

For a proved primitive, the core states the obligation over the operands'
models: `PSigma.fst` of each snapshot, a `Nat` or an `Int`. `a < b` on
`Nat` is `Nat.le (Nat.succ a) b` and `!p` is `p -> False`. The declared
proof parameter's type must convert to it. Built so far: unsigned `+`
(`a + b < 2^W`), `-` (`b <= a`), `*`, `/` and `%` (`b != 0`); signed `/`
and `%` (`b != 0 && !(a == MIN && b == -1)`) and negation (`a != MIN`); a
narrowing conversion from an unsigned type. The rest (signed `+ - *`,
`<<`, conversions from signed types) need `Int` order or arithmetic or
`pow2` in the kernel's prelude; until it has them the core checker rejects
them, an implementation gap tracked in the issue. A
conversion that cannot fail owes nothing and is never proved.

## Rules

| Rule | Examples |
|---|---|
| `core.check.abort` | `litmus-packages/core-forms/abort-borrows-abort.accept.json`, `litmus-packages/core-forms/abort-borrows-heap.reject.json` |
| `core.check.absurd` | `litmus-packages/core-forms/unreachable-false.accept.json`, `litmus-packages/core-forms/loop-without-break.accept.json`, `litmus-packages/core-forms/unreachable-true.reject.json` |
| `core.check.prim` | `litmus-packages/core-forms/proved-add-obligation.accept.json`, `litmus-packages/core-forms/proved-add-other-proposition.reject.json` |

The core checks of each rule also run in the chapter 13 corpus, built by
`lean/Proverb/CoreSpec/KernelLitmus.lean`: 4 abort, 2 absurd and 13 proved
primitive programs in `litmus-chapter13/`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in source. |
| Contracts, logic and proofs | A proof of a proved primitive is checked against `ops.by.prop` by the kernel, so the typer and the kernel check it independently. |
| Ownership and permissions | `abort` borrows `Abort`; it is never consumed. |
| Erasure and runtime behavior | `abort &k` is the process abort; `absurd` compiles to nothing (unreachable). |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | Core errors only; elaboration never produces them for a well-typed program. |
| Trust model and Lean model | Both checkers implement all three; the corpus compares them. |

## Alternatives

Keep a bare `abort` as the dead end: contradicts `ops.abort.authority`.
Trust the proof parameter's declared type: puts the soundness of every
proved primitive on elaboration. State the obligation with `<=` against
`MAX` instead of `<` against `2^W`: works, but differs from `ops.by.prop`'s
wording, which the typer emits.

## Prior art

Lean's `absurd` and `False.elim`; Rust MIR's `Unreachable` terminator.

## Unresolved questions

None beyond the issue's C1 and C2. Next: `Int` order and arithmetic and
`pow2` in the kernel prelude, to state the remaining obligations.
