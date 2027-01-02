# A `using` block may use up its permission (RFC 0109, accepted, being built)

2026-12-23

- The block may pass the permission `enter` gave it by value. It must hold
  one of the same type at every exit, whichever one it is
  (`ops.using.deed`, `core.check.enter.pinned`). Before, only `exit` could
  take it. A helper that takes the permission and gives it back is now
  accepted.
