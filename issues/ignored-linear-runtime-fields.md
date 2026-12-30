# Ignored linear fields in runtime patterns

- **Kind:** task
- **Status:** open
- **Blocks:** compiler agreement on ignored linear fields
- **Rules:** `ops.pat.linear`, `types.class.discard`

## Compiler behavior

Reject a by-value pattern that ignores a linear part under a wildcard
or rest, even if the owner can be returned afterwards. Report this at
the source pattern before lowering.

## Log

### 2026-12-30, PR 1091

On the #1035 base the compiler accepts
[an ignored enum payload](../lean/Reference/finish/places/linear_match.reject.prvb)
and reports P0907 (Core move of a place that is not whole) for
[a record rest](../lean/Reference/finish/places/linear_let.reject.prvb).
The shared model rejects both under `ops.pat.linear`.
