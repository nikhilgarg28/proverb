# Recorded dependencies for item caches (RFC 0056)

2026-12-10

- No rule changes. Per-item caches (module signatures, typed bodies,
  lowered bodies, proof results, Core memos) are filed by path identity
  and reused only when the item's text and the declarations it consulted
  are unchanged, gated by `--verify-incremental` and a randomized edit
  test.
