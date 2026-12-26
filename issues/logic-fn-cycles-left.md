# What logic fns that call each other can't do yet

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.fn.total.group`, `logic.decide.fn`, `logic.fn.total`

## Goal

RFC 0127 lets logic fns call each other, each with a measure. Three forms are
still refused.

**`#[decidable]` fns in a cycle** (P0300). One that calls itself is accepted.

```proverb
#[decreases(n)]
#[decidable]
logic fn even(n: Nat) -> Prop { if decide!(n === 0) { 1 === 1 } else { odd(n - 1) } }
#[decreases(n)]
#[decidable]
logic fn odd(n: Nat) -> Prop { if decide!(n === 0) { 1 === 2 } else { even(n - 1) } }
```

The decider of a fn is written from its body and proved by its equation. In a
cycle the deciders call each other too, and so do their proofs. They can be
defined by the same recursion on fuel as the fns (`elab/src/from_typed/fuel.rs`).

**Measures of type `Int`** (P0300), for one fn as for a cycle. The rule allows
them, with a proof that the measure of a call is not negative.

**Derived `PartialEquiv`, `Equiv` and `ExactEquiv` on types that contain each
other** (P0326):

```proverb
#[derive(Logical, PartialEquiv)]
enum Expr { Lit(Nat), Block(Statement) }
#[derive(Logical, PartialEquiv)]
enum Statement { Skip, Let(Expr) }
```

The derived `equiv` of each calls the other's, and condition 4 of the rule keeps
members of a trait out of a cycle. A derive could define free functions in a
cycle, and have each implementation call its own. To allow trait members in
general would change the rule.

## Log

### 2026-12-26
Found while building RFC 0127.
