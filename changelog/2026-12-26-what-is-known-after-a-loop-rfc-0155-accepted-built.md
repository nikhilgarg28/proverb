# What is known after a loop (RFC 0155, accepted, built)

2026-12-26

- After any construct, a fact is known if every path that arrives there has it (`logic.facts.exits`).
- So `!(a || b)` is known after `while a || b`, and in its `else` block, unless a `break` or the `else`
  loses it (`logic.facts.loop-exit`). Chapters 5 and 40 no longer disagree.
