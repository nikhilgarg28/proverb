# Ignored fields in by-value let stay in the place (RFC 0207, accepted)

2026-12-30

- In a by-value `let` from an owned place, `_` and `..` leave the covered
  fields in that place (`ops.pat.let-place`).
