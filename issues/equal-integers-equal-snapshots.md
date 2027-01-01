# Does a hole know that equal integers have equal snapshots?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil, 2026-12-31, choosing option 1 (RFC 0225)
- **Blocks:** `Structural` for types with integers (RFC 0052)
- **Rules:** `logic.hole.fact`, `types.logical.snapshot.int`

## Question

Should `_` prove `snap!(a) === snap!(b)` from `a === b` for two integers or
two `char`s, which RFC 0110 refuses?

## Options

1. Yes, as the search's last step for such a goal. Recommended.
2. No. std gets a named lemma for each integer type.

## Log

### 2026-12-31, raised

The law of `Structural` could not be proved for any type with an integer in it.

### 2026-12-31, decided

Nikhil chose option 1 on a decision card at 17:15Z.
