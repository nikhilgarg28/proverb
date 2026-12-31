# A refused proof about a derived `==` should name the rewrite that works

- **Kind:** task
- **Status:** open
- **Rules:** `gen.derive.model.relations`, `logic.hole`

## Problem

A derived `==` compares which variant each value is and then the fields. It
doesn't unfold to a `match`, so this law is P0312:

```proverb
logic fn l(a: K, h: @(a == K::B)) -> @(match a { K::B => true, _ => false }) { h }
```

The message says only "this proof could not be checked against the declared
result", or "no fact in scope proves what this needs" where the proof is `_`.
Neither leads to what works: `match a { _ => h }`.

## Goal

A help line for a goal or a fact in scope that is a derived `==` on a value
whose variant isn't known, such as: "`==` compares which variant each value
is; `match` on `a` first, as in `match a { _ => h }`".

For a hole, the search has the goal and the facts at hand. Where a written
proof is refused, the error is made from the place of the proof alone
(`rejected_result` in `elab/src/from_typed.rs`), so the two propositions would
have to reach it first.

## Log

### 2026-12-31, filed

Asked for in the review of PR 1172.
