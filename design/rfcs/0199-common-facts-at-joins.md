# RFC 0199: keep only common facts after if joins

- **Status:** accepted
- **Issue:** issues/conditional-join-facts.md
- **Supersedes:** none

## Summary

Remove the special conditional snapshot equality previously specified
by `elab.join.value`. After an `if`, only facts every arriving path knows
survive, as already specified by `logic.facts.exits`.

## Motivation

The specification promised a conditional equality that the compiler
does not provide. This conflicted with the common-facts rule.

## Design

A join still lists written places. To carry a conditional equality past
the merge, each arm returns its value together with a proof of the common
proposition in the result type. This also applies to labelled blocks.

Keeping the special equality would require the compiler and model to
create evidence that neither arm supplies as a common fact. The owner
chose the common-facts rule and retained the compiler's existing behavior.
See the [decision record](../decisions/if-joins-keep-common-facts.md).

## Interactions

The place list and availability rules for joins still apply.

## Alternatives

Keep the implicit equality and make each predecessor prove it. This
would require a special rule in addition to the common-facts rule.

## Prior art

RFC 0155 specifies the intersection of facts on all arriving paths.

## Unresolved questions

None.

## Rules

| Rule | Examples |
|---|---|
| `logic.facts.exits` | `litmus/logic-facts/shared-proofs-join-maximum.accept.prvb`, `litmus/logic-facts/shared-proofs-join-equality.accept.prvb` |

The two existing `shared-proofs-join-condition` rejection cases are
retagged to the common-facts rule. Their source and expected errors are
unchanged.

## Reworded rules

| Rule |
|---|
| `ops.block.label` |
| `ops.label.needs` |
