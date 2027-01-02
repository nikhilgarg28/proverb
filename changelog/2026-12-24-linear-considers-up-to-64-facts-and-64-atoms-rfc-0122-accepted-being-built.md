# `linear` considers up to 64 facts and 64 atoms (RFC 0122, accepted, being built)

2026-12-24

- Before, the limit was 32 of each (`logic.hole.linear.facts`). A loop unrolled
  by hand, or a routine written instruction by instruction, passes it with about
  15 to 30 steps.
