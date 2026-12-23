# May a `using` block use up its permission, if it holds an equal one at every exit?

- **Kind:** decision
- **Status:** open
- **Blocks:** lending a stack block to an allocator through `using`; the build of RFC 0109
- **Rules:** `ops.using.deed`, `core.check.enter.pinned`

## Question

[RFC 0109](../design/rfcs/0109-using-permission-back.md) lets the block pass
its permission by value. The owner chose U1 on 2026-12-23. The rest are the
agent's, logged for the owner's review with the RFC.

| # | Question | Options | Recommended |
|---|---|---|---|
| U1 | May the block use up the permission it holds? | (a) Yes, if it holds one of the same type at every exit. (b) No, only lend it | (a), chosen by the owner |
| U2 | Which permission does an exit take? | (a) One the block itself received, from `enter` or since. (b) Any the function holds, outer blocks' included | (a): with (b) an inner block could take an outer block's, and the error would be reported at the outer block |
| U3 | What does the core record? | (a) The `exit` function at its key. (b) Also the type, or the place, of the permission | (a): the call's own typing fixes the type |

## Log

### 2026-12-23

Asked for by the design of stack blocks lent to an allocator, whose
`adopt` takes the permission and whose `release` gives an equal one back.
