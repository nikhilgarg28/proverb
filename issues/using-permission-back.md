# May a `using` block use up its permission, if it holds an equal one at every exit?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0109, accepted 2026-12-23
- **Blocks:** lending a stack block to an allocator through `using`
- **Rules:** `ops.using.deed`, `core.check.enter.pinned`

## Question

[RFC 0109](../design/rfcs/0109-using-permission-back.md) lets the block pass
its permission by value. The owner chose U1 on 2026-12-23. The rest are the
agent's, logged for the owner's review with the RFC.

| # | Question | Options | Recommended |
|---|---|---|---|
| U1 | May the block use up the permission it holds? | (a) Yes, if it holds one of the same type at every exit. (b) No, only lend it | (a), chosen by the owner |
| U2 | Which permission does an exit take? | (a) The one in the block's own place, which a permission given back refills, or else one a local of the block holds. (b) Any of the type that the block received. (c) Any the function holds, outer blocks' included | (a): branches and loops then follow the rule for any owned place. (b) needs a new rule for paths that hold different permissions. With (c) an inner block could take an outer block's |
| U3 | What does the core record? | (a) The `exit` function at its key. (b) Also the type, or the place, of the permission | (a): the call's own typing fixes the type |

## Log

### 2026-12-23

Asked for by the design of stack blocks lent to an allocator, whose
`adopt` takes the permission and whose `release` gives an equal one back.

A separate review found no unsound program. It found that the first draft,
U2 (b), relied on a rule for joins that does not exist, and that examples
decided earlier say the opposite. U2 (a) replaced it. It also found places
that still stated the old rule, and two examples with unrelated errors; all
are fixed. The text after these fixes has not been reviewed again.

10:28Z: the owner accepted RFC 0109 on a decision card, U2 and U3 included:
`design/decisions/rfc-0109-accepted.md`.
