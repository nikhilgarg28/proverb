# Should partial and total comparison share the model order?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Owner approval of the ordering plan on 2026-12-29
- **Rules:** `gen.std.logical`, `gen.std`, `gen.std.compare`, `logic.eq.equiv`

## Question

Should each type prove a separate agreement law, or should both comparisons
describe the same relation? The missing contract permits a comparison
returning None even on two equal numeric keys. Separate relations would
require an extra law from each type that supports both operations.

## Log

### 2026-12-29

The owner approved a single logical relation, explicit contracts on all
results and operators, and ordinary inheritance. A distinct order such as
reverse order can use a distinct logical model. See [RFC 0184](../design/rfcs/0184-one-model-order.md).
