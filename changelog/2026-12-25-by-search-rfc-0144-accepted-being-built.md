# `by search` (RFC 0144, accepted, being built)

2026-12-25

- `search` is in the prelude beside `check`, `compute` and `linear`, so
  `prove!(_) by search` replaces `prove!(_) by |g: Goal| g.search(names!())`
  (`logic.prove.strategy`).
