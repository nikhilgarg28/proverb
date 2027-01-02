# `linear` counts only facts that can help (RFC 0165, accepted, not on main yet)

2026-12-26

- A fact that holds for some value of an unknown, whatever the others say, no longer counts towards the
  limit of 64 facts (`logic.hole.linear.facts`). A function can mask one variable many times.
