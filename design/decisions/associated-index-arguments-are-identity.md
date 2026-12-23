# Nikhil: an associated type's logical arguments are part of its type, so `S::Inside<{k}>` and `S::Inside<{j}>` are one type only when `k` and `j` are the same term

- **Aliases:** —
- **Date (UTC):** 2026-12-19 15:38Z
- **Rules or area:** ch7 `gen.assoc`; ch6 `ops.using.key`; the type checker's projections
- **Source:** thread "Build using blocks and Lend end to end" (card, then "Let's do option 1" after an explanation). The options were: part of the type, in the type checker as in the core (chosen); ship without it, so a generic scope works only with a fixed `Inside` (rejected); fill in the key for a `using` block's own types only (rejected: a special case that cannot tell nested blocks over the same `S` apart).
- **Serves:** `using` over a scope of a type parameter; values entered under different keys are not confused, and the type checker reports it rather than the core.
- **Recorded in:** RFC 0087 (S7)
- **Audit:** —
