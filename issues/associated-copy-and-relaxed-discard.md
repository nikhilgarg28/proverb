# Copy and relaxed Discard on the same associated type

- **Kind:** task
- **Status:** closed
- **Closed by:** [PR #939](https://github.com/nikhilgarg28/proverb/pull/939) and the checked class compatibility theorem on [PR #933](https://github.com/nikhilgarg28/proverb/pull/933)
- **Rules:** `gen.assoc`, `types.class.copy`, `gen.assoc.copy`, `gen.assoc.discard`, `core.check.trait`

## Required behavior

Reject a trait member declared with both `Copy` and `?Discard` at the
member's declaration, even in a trait with no implementations or callers.
`gen.assoc` defines the member as an implicit type parameter of the trait.
`types.class.copy` forbids precisely this pair of bounds on a parameter.
Source checking reports P0215 and Core admission rejects the corresponding
trait header. A single class marker, and markers on different members,
retain their individual meanings.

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

### 2026-12-27, declaration rule confirmed

The owner confirmed rejection at the declaration, matching ordinary type
parameters. The existing rules already establish this outcome.
[Associated types](../spec/07-generics.md) and
[Copy declarations](../spec/02-types.md).


### 2026-12-27, implementation and proof

[PR #939](https://github.com/nikhilgarg28/proverb/pull/939) adds the source
and Core declaration checks. The four-case check now rejects exactly the
combined marks. The grounding branch proves the two outcomes of the
actual Core header checker against a joint model and derives class
compatibility in every admitted program.
