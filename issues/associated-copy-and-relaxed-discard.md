# Copy and relaxed Discard on the same associated type

- **Kind:** decision
- **Status:** open
- **Blocks:** an unconditional proof that the generic Discard query accepts every Copy type in every admitted program
- **Rules:** `types.class.copy`, `gen.assoc.copy`, `gen.assoc.discard`, `core.check.trait`

## Question

Should a trait declaration reject `type Item: Copy + ?Discard;`, or accept
it and guarantee Discard to generic callers through the Copy bound?

Every Copy type is Discard. Ordinary type parameters reject the combination.
For associated types, G6 makes unmarked outputs Discard, permits linear
outputs with `?Discard`, and allows copying when a declaration or known
equality guarantees Copy. The decided cases specify the individual marks.
The choice here concerns writing them together on a single declaration.
[G6](core-generics-choices.md#g6-associated-type-classes-follow-declared-guarantees)
and [RFC 0079](../design/rfcs/0079-m1-owner-decisions.md) give the existing
requirements. Neither resolution changes an individually marked declaration.

Rejecting both marks follows the ordinary parameter rule and locates the
diagnostic at the declaration. Accepting both keeps that spelling legal
and requires the source and Core class queries to agree that the resulting
output is Discard. The first option is recommended.

## Log

### 2026-12-27, verification on PR #933

The source bound query independently records the two marks. On a Core
program containing only the trait declaration, program admission accepted
all four combinations. The receiver of the subsequent type query was a
parameter bounded by that trait. Its projection remained abstract in each
case. The observed class results were:

| Declaration of Item | Copy | Generic Discard |
| --- | --- | --- |
| No class bound | false | true |
| `Copy` | true | true |
| `?Discard` | false | false |
| `Copy + ?Discard` | true | false |

The theorem `AssociatedAdmission.compatible` isolates the missing
requirement. In every accepted Core program the names in both class lists
already refer to declared members. For the class implication at abstract
members, the remaining requirement is that their marks be disjoint.
The separate whole-local discardability test already accepts every value
the checker classifies as Copy.
