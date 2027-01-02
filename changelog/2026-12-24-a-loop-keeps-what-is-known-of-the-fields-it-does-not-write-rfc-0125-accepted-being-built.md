# A loop keeps what is known of the fields it does not write (RFC 0125, accepted, being built)

2026-12-24

- A join point and a loop list the fields written, such as `p.x`, instead of
  the whole struct (`core.check.join`, `core.check.loop`, `elab.join`). What is
  known of `p.y` stays known after a loop that writes only `p.x`
  (`logic.version`). Before, the loop forgot it, and an `if` carried one fact
  for each field it had not written.
