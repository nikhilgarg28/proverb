# The left side of `&&`, `||` and `==>` is not known to the right side in every place

- **Kind:** task
- **Status:** closed
- **Closed by:** the PR that takes the proofs out of a proposition (`lifted.rs`), after RFC 0113's build
- **Blocks:** statements about `l[i]` in the result of a logic fn and in a run-time body
- **Rules:** `logic.facts.flow`, `logic.hole`

## Goal

`logic.facts.flow` makes the left side of `&&` and `==>`, and the negation of the
left side of `||`, a fact for the proofs that the right side leaves. The compiler
does this in the body of a logic fn and in the contract of a run-time fn. It does
not in two other places:

```proverb
logic fn sub(a: Nat, b: Nat) -> Nat needs(@(b <= a)) { a - b }

// The result of a logic fn: P0300, "a proof left to find here"
logic fn f(a: Nat, b: Nat) -> @(b <= a ==> sub(a, b) === sub(a, b)) { |_h| _ }

// The body of a run-time fn: P0312
fn g(a: Nat, b: Nat) { let _k: @(b <= a && sub(a, b) === 1 ==> true === true) = _; }
```

## Required behavior

Both are accepted, and `sub(a, b) === 1 && b <= a` is rejected in both places
(P0312). `decide!` of the same propositions follows (`logic.decide`). A
proposition written in a contract and again in a body stays the same proposition.

## Where

`Types::logic_op` and `Types::decide` in
`compiler/crates/elab/src/from_typed/logic.rs` notice that the right side leaves a
proof by the length of `Scope::holes`. That is `None` in a signature, where no
proof can be left, and in a run-time body, whose proofs are numbered by
`Scope::next_id`.

## Log

### 2026-12-23, build of `decide!` on a right side that uses the left

Found while making `decide!(i < len(l) && l[i] === 0)` work in logic fn bodies.

### 2026-12-23, fixed

The cause was wider than the title says. In a run-time body, no proof under a
`==>`, `&&` or `forall` of a proposition was ever searched for, whichever side
it stood on. In the signature of a logic fn, no proof was at all.

Each such proof is now a fact of its own, over the variables around it, which the
proposition names: a definition for a signature, a `let` before the statement in a
body. `_` also did not use the right side of a fact `p && q` or `p ==> q` where `q`
relies on `p`; now it does (`logic.hole.fact`).

Two places are left, each with an issue: a trait member's signature
([proof-in-a-member-signature](proof-in-a-member-signature.md)) and a proof that a
loop keeps ([proof-in-a-kept-proposition](proof-in-a-kept-proposition.md)).
