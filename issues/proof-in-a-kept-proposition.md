# A kept proof whose proposition has a proof about a changed place is a compiler error

- **Kind:** task
- **Status:** open
- **Blocks:** loops that keep a fact about `l[i]`, with `i` changing
- **Rules:** `logic.kept`, `logic.kept.loop`, `logic.hole`

## Goal

```proverb
logic fn sub(a: Nat, b: Nat) -> Nat needs(@(b <= a)) { a - b }

fn count(a: u32, b: u32) needs(@(b < a)) {
    let mut i: u32 = b;
    let mut k: @(i <= a && sub(a, i) === sub(a, i)) = _;
    while i < a { i = i + 1; k = _; }      // P0907
}
```

The compiler reports P0907, a bug of its own, at the assignment in the loop.

## Required behavior

Accepted: the proposition of `k` is a template over `i`, and the call of `sub` is
allowed for every `i` that the template's own left side admits. Where only a fact
about the first value of `i` allows the call, the declaration is rejected (P0312).

## Where

`Body::lift_proofs` in `compiler/crates/elab/src/from_typed.rs` names a proof about the
value `i` has at the statement. `kept_param` then states the template for the value `i`
has at the loop's head, where that proof is about another number. The proof has to be a
function of the places that the template reads.

## Log

### 2026-12-23

Found with [left-side-facts-outside-logic-bodies](left-side-facts-outside-logic-bodies.md).
It is older than that fix: the same program fails the same way without it.
