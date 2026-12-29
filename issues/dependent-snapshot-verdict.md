# Which proof should fail for the dependent snapshot example?

- **Kind:** decision
- **Status:** open
- **Blocks:** reconciling the decided examples for dependent struct fields and equality replacement
- **Rules:** `types.struct.dependent`, `logic.eq.replace`

## Question

The [acceptance](../litmus/logic-rewrite/snapshot-rewrite-dependent-fields.accept.prvb)
and [rejection](../litmus/logic-rewrite/snapshot-rewrite-dependent-fields-variant-2.reject.prvb)
contain the same program. Should the rejection require an additional
false fact about the count while retaining the snapshot equality?

Both programs declare `evidence: @(count === 42)`, construct the value
with 42 and ask `inspect` to prove `snap!(value) === snap!(other)`.
The rejecting question describes a change to 43. Only the question
and the P0312 expectation differ. A single input cannot have an accepted
derivation and a justified rejection, even with freedom to choose among
several error codes. This conflict concerns the examples. It does not
establish a contradiction between the two English rules.

## Options

1. Keep the acceptance. In the rejecting example alone, ask `inspect` for
   `@((snap!(value) === snap!(other)) && (value.count === 43))`.
   Keep the existing proof field, initializer and P0312 at the hole.
   I recommend this option because the evidence fixes the count at 42,
   and changing the field declaration instead could reject the initializer
   before reaching the intended proof obligation.
2. Make both examples test the count explicitly, with the same snapshot
   equality and a conjunct about 42 on the accepting side and 43 on the
   rejecting side. This also changes the decided acceptance.

Both options preserve [RFC 0080](../design/decisions/rfc-0080-accepted.md)
and [RFC 0120](../design/decisions/rfc-0120-accepted.md). Neither restores
the [removed statement](../design/decisions/rewrite-is-removed.md).
Changing a decided program requires the owner's instruction. The
alternative proof obligations have yet to be checked.

## Log

### 2026-12-28, PR #951

Found while formalizing dependent tuples and their shared field rules
on #933. Comparing the decided single-file programs under `litmus/`
after stripping test annotations, trailing whitespace and empty lines
found one pair with opposite outcomes. A direct diff confirms that
only annotations differ. Both fixtures remain unchanged.
