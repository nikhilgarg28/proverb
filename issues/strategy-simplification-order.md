# When two simplifications apply, which result does the next step see?

- **Kind:** decision
- **Status:** open
- **Blocks:** unique results for competing simplifications and for a sequence of learned facts
- **Rules:** `logic.strategy.steps`, `logic.strategy.goal`, `logic.strategy.equation`, `logic.eq.replace`

## Question

[Chapter 101](../spec/101-proposed-proof-strategies.md) selects the
outermost, then leftmost match. It says that a rewrite replaces every
occurrence of the chosen left side. A strategy can inspect the result
with `g.want()` and `g.facts()`, so even provably equal answers can lead
to different proofs.

Suppose a strategy may use this lemma and has a fact that `c` holds.

```proverb
logic fn pick(c: bool, a: Nat, b: Nat) -> Nat {
    if c { a } else { b }
}

logic fn fold_pick(c: bool, a: Nat, b: Nat)
    -> @((if c { a } else { b }) === pick(c, a, b))
{
    prove!(_) by |g: Goal| g.open(names!(pick)).check()
}
```

When `g.simplify(names!(fold_pick))` reaches `if c { a } else { b }`,
taking the branch yields `a`. Applying the lemma first yields
`pick(c, a, b)`, which stays opaque because the strategy did not name
`pick`. Both apply at exactly the same subterm.

For `learn`, take two facts, newest first, that open to `p` and `q`.
Adding their results one by one while scanning newest first puts `q`
ahead of `p`. Adding them as one group in the original order puts `p`
first. If an earlier result can discharge a later lemma premise,
even the resulting propositions can differ. The
[accepted RFC](../design/rfcs/0101-proof-strategies.md) preserves
the old goal and facts. It does not specify the order of the new ones.

## Options

1. At the selected occurrence, prefer a decided branch, then try names
   in written order. Alternatively give the names priority. Two matching
   names can also compete directly. A reflexive lemma could consume the
   entire budget if it counts as an applicable rewrite.
2. Count an application of an equation to all copies as one rewrite,
   or charge each replaced copy. The latter would need a rule for a
   match with more occurrences than the remaining budget.
3. Simplify all input facts against the original context and prepend the
   changed results in their original order. Alternatively add each result
   immediately, specifying the scan direction and whether the new facts
   participate in the remaining simplifications. Specify also whether a
   fact returning to its original form contributes a duplicate.

The proposed combination is branch first, then names in written order,
skipping identity rewrites. Count one application to all copies. Use a
snapshot of the original facts and prepend only changed results in
newest-first order. The limits remain 100 for a goal and 20 per fact.

## Log

### 2026-12-28, grounding review for PR #933

The order and budget questions concern what a subsequent step can
observe. All choices still require kernel checking. The proposal awaits
an owner decision. No decided example changes.
