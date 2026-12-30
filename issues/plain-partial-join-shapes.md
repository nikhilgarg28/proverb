# When arrivals leave a plain local in different shapes

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's decision in [RFC 0203](../design/rfcs/0203-plain-locals-with-different-join-shapes.md)
- **Blocks:** none
- **Rules:** `values.open.join`, `core.check.join`, `core.check.loop`

## Question

Can branches reach the same join after moving different fields of an
owned, unborrowed plain local? The compiler accepts it and makes the
local unavailable, while the prior rule only names whole and moved-out.

## Log

### 2026-12-30, milestone 4

The owner accepted differing shapes, including at loop exits. A whole
assignment to a mutable local restores availability. The same shape is
preserved under the ordinary join rules. The nonplain and back-edge
restrictions still apply. [Discussion](https://github.com/nikhilgarg28/proverb/issues/1031) · [Decision](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210415035)
