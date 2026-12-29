# Bindings that cross a contract join

- **Kind:** decision
- **Status:** open
- **Blocks:** defining the complete output of a branch merge in RFC 0135
- **Rules:** `fn.contract.tail.branches`, `fn.contract.tail`, `fn.contract.explicit.named`, `fn.contract.scope`

## Question

What may a caller name after an `if` whose branches agree on the proofs
but disagree on an earlier permission those proofs mention? And which
public label, if any, survives a change of label between branches?

## A dependency on a missing permission

Consider these two lists after substituting the branch result. Here
`P` depends on the first permission. `Q` is independent. Take the
permissions to be droppable so cleanup imposes no further obligation.

```text
then   gives(t: Ticket,           h: @(P(t)), j: @(Q))
else   gives(t: Ticket, u: Other, h: @(P(t)), j: @(Q))
```

The [scope rule](../spec/04-functions.md#contracts) allows a later
entry to name an earlier one. [Chapter 135](../spec/135-proposed-contracts-as-parameters.md#what-leaves-a-block)
compares proofs and other entries separately. Both permissions stay
inside under the [decision on differing permissions](../design/decisions/differing-branches-drop-permissions.md).
Comparing proof syntax alone would now export a reference to a
permission that has no name at the join. The block rule already rules
this out. Two ways of applying it give different answers for `j`.

1. Identify lists that disagree. Remove any entry that depends on an
   entry staying behind, including through earlier dependencies. Compare
   the residual lists. Here `j` alone survives.
2. Require the entire proof list to be readable after the merge.
   Here neither proof can be named. A caller can still use facts
   available on every path under the ordinary unnamed fact rules.

The first preserves more bindings. The second preserves the existing
all-or-nothing comparison for each list. In either case, a branch
retaining a linear permission must still account for it before exit.

## Different public labels

Suppose `a` gives `left: Ticket` and `b` gives `right: Ticket`.
A positional binding works regardless of label. Does the following
named binding work?

```proverb
let r # {left: received} = if c { a() } else { b() };
```

[Named arguments and results](../spec/18-proposed-fungible-contracts.md)
take public labels from a selected declaration. There are two such
declarations here. Using the first reaching branch gives a deterministic
answer but makes swapping the arms observable. Requiring agreement
on a label at the same position within the same list allows only
positional binding for this slot. The permission still crosses either way.

## Log

### 2026-12-29, PRs #933 and #951

The [Lean examples](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/TailDisputes.lean)
show the missing reference and the different label verdicts. A separate
[scope check](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/TailGate.lean)
marks the candidate for review. Neither policy is a language decision yet.
