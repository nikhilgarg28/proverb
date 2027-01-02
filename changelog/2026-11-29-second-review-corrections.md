# Second review corrections

2026-11-29

- The core says where a permission is: in the logical context or in a whole
  place. `take` and `put` move one between the two, and `unpack` and `pack`
  divide and gather a struct's holdings. Before, an opened field's content
  was a projection of a snapshot, which grants nothing, so the core could
  not account for a function using a token stored in a struct.
  (`core.ctx.own`, `core.check.take`, `core.check.put`, `core.ghost.homes`)
- The `needs` arguments of a call are no longer all sent to the kernel:
  proofs are, permissions are checked as in a step. (`core.check.call`)
- `Held<T>` of a declared-linear type is linear even when it holds nothing.
  Before, `held(ticket)` could discard a linear value with no permission in
  it. (`types.logical.held`)
- `aligned_alloc` is imported with C's own result, a nullable pointer, and
  its permissions are indexed by that result. `Raw` is built in Proverb.
  Before, the import returned a three-field struct that C does not return.
  (`mem.alloc.sys`, `mem.model`)
- The arena's resource has one representation for every combination, so the
  unit law holds. Before, joining the authoritative part with the empty
  piece gave a different constructor. (`examples/arena.prvb`)
- Validate-two is a sixth trusted token rule, for two borrowed tokens whose
  values differ. Before, the arena's helper joined two borrowed tokens,
  which is unsound if both borrows are of one token.
  (`perm.rules.validate-two.borrowed`)
- The arena's free list has a no-duplicates invariant. Without it `insert`
  could not prove that the index it took is no longer free.
