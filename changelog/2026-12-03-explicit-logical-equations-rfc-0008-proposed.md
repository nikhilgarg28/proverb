# Explicit logical equations (RFC 0008, proposed)

2026-12-03

- Generalize explicit body access to inherent and trait implementations sharing
  a canonical receiver constructor in the defining module or its descendants;
  free helpers use module ancestry without the receiver restriction.
- Make `unfold!(call)` a built-in expression returning an ordinary checked `===`
  proof for one instantiated body layer. Replace the proposed scoped opening
  statement; equation production alone has no comparison effect. Existing
  equality lemmas and `rewrite ... using` provide folding and substitution.
- Retain opaque defaults, separate source visibility, exact captures, checked
  dependencies and erasure. No new trust or general macro mechanism is added.
  The owner authorized implementation in #59 assuming #65 will be accepted.
