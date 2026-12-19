# RFC 0084: Consolidate integer, permission and match amendments

- **Status:** draft
- **Issue:** issues/shift-fit-obligation.md
- **Supersedes:** none

## Summary

Publish the accepted amendments in the chapters that readers encounter
first. Preserve rule identifiers, decisions and example outcomes. This
patch changes no compiler behavior and introduces no trusted component.

## Motivation

For `128u8 << 1u32`, a count below eight still produces 256. A caller
reading only chapter 6 would expect a runtime abort. A caller reading
chapter 37 must establish a false bound. Likewise, a reader of chapter 4
could conclude that a second eligible permission forces an explicit
argument even when chapter 18 specifies which permission to take.

## Design

[Chapter 18](../../spec/18-proposed-fungible-contracts.md) records RFC
0003's withdrawal of implicit checks. Keep the identifiers of the withdrawn
arithmetic rules as pointers. RFC 0033 fixes the mathematical meaning of
shifts. Its abort language conflicts with the subsequent amendment of
`ops.split` in [chapter 37](../../spec/37-proposed-proof-slots.md).
Apply RFC 0036's explicit fit obligation both with and without `by`.
The in-range example in [left-shift-fits](../../litmus/ops-int/left-shift-fits.accept.prvb)
and the explicit checked operation in
[left-shift-overflow](../../litmus/ops-int/left-shift-overflow.accept.prvb)
exercise different contracts.

RFC 0003 withdraws `perm.state.choose`. A nonfungible budget travels
as an ordinary argument even when there is only one budget in scope.
Use RFC 0080's `fn.contract.find.choice` for omitted permissions. In
[the lookup example](../../litmus/fn-contract/contract-lookup-order.accept.prvb)
the compiler reserves explicit places first. The
[negative control](../../litmus/fn-contract/contract-lookup-order-variant-3.reject.prvb)
shows why the order matters. Failure of a later state proof does not
trigger a different choice.

RFC 0034 distinguishes a bare Core tag from an empty binder list.
Apply that distinction in chapters 13 and 14. The owner’s subsequent
decision on moves in [chapter 3](../../spec/03-values-and-places.md)
makes the generic match in [chapter 35](../../spec/35-proposed-consuming-arms.md)
valid. The older P0305 expectation in
[generic-enum-matched](../../litmus/core-case-consume/generic-enum-matched.reject.prvb)
predates that decision. Leave the historical fixture unchanged pending
owner review.

## Rules

No new rules. The following edits incorporate existing amendments.
The region of `ops.precedence.chain` includes the following heading.

## Reworded rules

| Rule |
|---|
| `ops.precedence.chain` |
| `ops.split` |
| `ops.proved.flow` |
| `ops.assert` |
| `ops.checked.option` |
| `ops.checked.elide` |
| `ops.int.bits` |
| `ops.int.convert` |
| `ops.int.div` |
| `compile.overflow` |
| `fn.contract.discharge` |
| `fn.contract.return` |
| `perm.state.choose` |
| `elab.perm-search` |
| `core.syntax.statements` |
| `core.check.case` |
| `elab.table` |

## Interactions

The bounds use the existing result type. Proof search, explicit proofs,
permission modes and ownership remain governed by the cited records.
There is no new syntax, runtime check, cache input, ABI change or Lean
rule. The trust table summarizes the [accepted compiler design](../compiler.md).
P0312 remains the diagnostic for an unproved obligation.

## Alternatives

Leaving revisions only in later chapters requires readers to discover
every amendment. Removing the earlier identifiers would break references
from examples and issues.

## Prior art

[RFC 0074](0074-subset-build-decisions.md) records wording changes
separately from new rules.

## Unresolved questions

The [shift issue](../../issues/shift-fit-obligation.md) remains open for
owner confirmation of the reading above. Adopting an implicit test would
require revisiting the accepted proof obligations. Verify the rule index
and existing examples with the repository checks. The examples here
illustrate the specification and make no execution claim.
