# What a loop's exits prove

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0040 on 2026-12-09, recorded on PR #148
- **Blocks:** RFC 0040; named loop conditions and loop `gives` in the parser, type checking and elaboration
- **Rules:** `ops.loop.named`, `ops.loop.gives`, `ops.for.place`, `logic.facts.loop-exit`, `syntax.expr`

## Scope

After a loop that a `break` leaves, nothing about its exits is known
except through kept bindings (`logic.facts.loop-exit`). The owner asked
for a way to know after a loop that its condition ended, breaks included,
with every proof explicitly capturable.
[RFC 0040](../design/rfcs/0040-loop-exits.md) proposes it.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| L1 | How is a fact after a loop with breaks stated? | (a) a loop `gives(h: @Q)`, proved at every exit, `h` after the loop; (b) `while h: c` gives `@(!C \|\| P1 \|\| ..)` from `break # (pi)`; (c) kept bindings only, as today | (a) |
| L2 | Does `while h: c` name the condition? | (a) yes: `@C` in the body, `@!C` after a loop no `break` leaves, out of scope otherwise; (b) in the body only; (c) `@C` in the body and `@!C` in the `else` block, never after the loop (facts leave through `gives`) | (c), the owner's revision |
| L3 | How does a `break` pass proofs? | (a) `break # (p)` / `break e # (p)`, as `return e # (p)`; holes otherwise; (b) holes only | (a) |
| L4 | Which loops take `gives`? | (a) `while`, `while let`, `for` and `loop`; (b) `while` only | (a) |
| L5 | May a loop's `gives` hold permissions? | (a) proofs only; (b) what a function's `gives` holds: proofs and permissions, each exit passing them found by exact type or explicitly | (b) |
| L6 | How does the condition-false exit pass proofs and a value? | (a) by writing the loop as `loop { if h: !c { break # (p); } .. }`, no new syntax; (b) `else # (p)`, a proof slot only; (c) an `else` block after the body of `while`/`for`, run only at that exit, giving the loop's value and its `gives` entries on its tail (`v # (p)`), as a `break` does; no `else` means `()`; `loop` takes none | (c) |
| L7 | How are a loop's entries bound? | (a) as a call's: `let r # (e) = loop gives(..) { .. };`, `let _ # (e) = while ..;`, unbound entries unnamed facts; the block's names label entries for `break # {h: p}`; (b) the block's names bind after the loop directly | (a) |
| L8 | How does a `for` loop state a fact about its position (the processed prefix), which most loop postconditions need? | (a) `for x in &mut it` advances a named iterator in place; kept bindings and `gives` mention its model (`r.start`, `it.pos`); `a..b` is a std `Range<T>` with `next` contracts, `&mut I: Iterator`, `ops.for.lend` only when `&mut p` is not an `Iterator`; (b) no change: such loops are written as `while` over a counter | (a) |
| L9 | Can each step's `next` proof be named? | (a) `for x # (st) in &mut it` (and `while let p # (st) = e`): `#` after the pattern as in `let`; `st` proves the `Some` step in the body and the `None` step in the `else` block, never after the loop; (b) no name: the step fact is known unnamed only | (a) |

## Log

### 2026-12-09

Raised with RFC 0040 at the owner's request.

### 2026-12-09, review

A fresh review found: stale facts at the condition-false exit (now only
`!C`, kept bindings and unwritten places, with a reject); no versions or
scope for entries (templates as kept bindings, names before the loop);
`while h: let` after the loop contradicted RFC 0039 (now unnamed, as after
`if h: let`'s else); no explicit form at the condition-false exit (L6);
binding of entry names and shadowing; `for` exits; what is and is not an
exit; `break # (..)` without `gives`; `break f(x) # (p)` (the `#` is the
break's, as for `return`); the contextual `gives`; `kept-at-exit` and
`break-explicit` and two error texts; and 11 missing examples, added.

### 2026-12-09, owner questions

The owner wants no invariant construct (kept proof bindings plus this
syntax cover it), asked how `for` loops work, whether a loop's `gives`
holds what a function's does, and whether a loop binds like a call. The
RFC now has: examples (the invariant case with a kept binding, a search
with an early break, `for` over a range, `while let` over an iterator,
nested loops, `continue`, `loop` with a value and a proof, a permission);
L5 recommends (b), proofs and permissions as for functions (logical
values are results, which for a loop is its `break` value, as
`fn.contract.only` puts them); new L7, the loop binds like a call.

### 2026-12-09, for loops without the counter

The owner asked whether the facts wanted after real `for` loops can be
stated without the loop variable. Eight worked loops (RFC 0040, "Worked
loops") show they cannot in general: universal facts over the processed
prefix need a position; only facts about unwritten state, existential
facts and facts passed out by `return`/`break` work. New L8.

### 2026-12-09, explicit proof at the false exit

The owner asked for a direct way to supply the condition-false exit's
proof when search fails. L6 now recommends (b), `else # (p)` after the
body, a slot like `break # (p)`; the rewrite into `loop` is no longer
the answer. L8 gets a detailed design in the RFC ("A named iterator in
place").

### 2026-12-09, a full `else` block

The owner asked that the loop `else` be a full block giving what a
`break` gives, value and `gives` entries. L6 now recommends (c). The
RFC's iterator section is the complete example he asked for.

### 2026-12-09, naming the step proof

The owner asked whether the step fact entering implicitly is enough, and
for an explicit form. It is enough for the worked loops; L9 adds the name
form `for x # (s) in &mut it`, by his rule that every implicit proof can
be captured.

### 2026-12-09, acceptance

The owner accepted RFC 0040 with every recommendation: L1 (a), L2 (a),
L3 (a), L4 (a), L5 (b), L6 (c), L7 (a), L8 (a), L9 (a). He confirmed the
full `else` block, `Iterator::step` tied to `next`, iterating a named
iterator in place, and `for x # (st) in ..`. The std side (`step`,
`Range<T>`, the slice iterator) goes to a std design PR.

### 2026-12-09, names stay in the loop

After acceptance the owner revised L2: a loop's names (`h` of
`while h: c`, `st` of `for x # (st) in ..` and of a `let` link) are never
in scope after the loop, even when no `break` leaves it; a fact leaves
through the loop's `gives`, proved in the `else` block where `h: !C` is
known. L2 is now (c) and L9 follows. The unnamed `!C` after a breakless
loop (`logic.facts.loop-exit`, an earlier rule) is unchanged.

### 2026-12-09, owner (via the coordinator)

The owner dropped the unnamed `!C` after a breakless loop too: every fact
leaves a loop only through its `gives`. `logic.facts.loop-exit` and
`ops.match.while-let` are revised so that the negation (or the non-match)
is known in the `else` block only. Fixture `while-let-exit` now states
its fact in a `gives`; new reject `exit-fact-dropped`.

### 2026-12-15, PR #242, owner review of the migration

Share common facts at loop exits with ordinary joins when practical.
Use explicit guarantees alone if sharing costs too much to implement
or compile. Keep iteration invariants explicit.
See [decision 11](m1-owner-decisions.md).
