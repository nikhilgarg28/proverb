# Slot and structural partial values

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval of RFC 0075
- **Rules:** `partial.slot`, `partial.finish`, `partial.partible`, `partial.empty`

## Decision

A slot is the all-or-nothing leaf. An array of slots receives whole values.
An array of Partial<Point> receives fields independently. The checked
relation also admits shallow opening of a whole array to slots, enabling a
library map that takes one source, applies the step and writes one destination
in order. The proof tracks the consumed prefix and the relation on outputs.
An ordinary Partible implementation must satisfy the associated bound.
Matching names and machine sizes do not authorize a private constructor.
Inspect both directions in the model, then each backend, including shared
generic bodies. Reject stale tag facts after a take or exclusive write.

## Alternatives

An unchecked layout cast could forge an invariant. An ordinary element loop
can have a real load and store on every iteration. Preserve its recursive
meaning and check the erased representation before eliminating the conversion.

## Log

### 2026-12-13

The owner approved the slot-first design with designated companions and
no implicit loss of linear or destruction obligations. The structural
trait is named Partible. See [RFC 0075](../design/rfcs/0075-partial-values.md).
