# Core semantics ([design/core-semantics.md](../design/core-semantics.md))

2026-12-01

- State ownership soundness for permission-free linear values. Opening a
  struct no longer permits plain or absent fields to hide an enclosing
  `!Discard` obligation; explicit destructuring consumes that obligation.
  Runtime moves still read without invalidating storage.
- Define permission-bearing construction through open fields and `pack`,
  defer dependent field compatibility to packing, and require every whole
  value to have all active components initialized.
- Permit an owned, unborrowed plain local to merge as unavailable after a
  conditional move. Previously every whole/moved-out mismatch was an error.
- Give core integer literals their resolved width and signedness, and
  require independent range validation after source type checking.
- Specify size zero and alignment one for empty runtime payloads.
  Replace address-only cell identity with erased origins and slots;
  retyping transfers authority between views and zero-sized regions get
  fresh origins through Create. No runtime identity machinery is added.
- Adopt the revised holds and scopes of `core-contents`, retaining old
  facts at old versions and semantic lifetime freshness on each entry.
