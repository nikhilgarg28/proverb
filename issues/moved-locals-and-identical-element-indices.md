# Moved locals and identical element indices

- **Kind:** decision
- **Status:** closed
- **Closed by:** [the moved-local decision](../design/decisions/reject-use-of-a-moved-local.md) and [the identical-index decision](../design/decisions/identical-mutable-element-indices.md)
- **Rules:** `values.moved`, `values.exclusive.elements`

## Question

Which existing ownership restrictions should chapter 3 state explicitly for
a moved local and for two element accesses at identical indices?

## Log

### 2026-12-29, PR #1004

The owner confirmed the [moved-local rule](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8200364382)
and the [identical-index rule](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8200627131).
[RFC 0200](../design/rfcs/0200-moved-locals-and-identical-element-indices.md)
records their rules and examples.
