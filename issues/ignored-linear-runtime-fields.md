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

### 2026-12-30, [follow-up review](https://github.com/nikhilgarg28/proverb/pull/1091#issuecomment-8239683700)

The acceptance is limited to a single-variant enum. A two-variant enum
already gives P0311. The ignored part remains in the original value, so
no linear value is lost. Omitting the final use of the owner, as in
`fn f(e: E) { match e { E::A(_) => {} } }`, also gives P0311.
For a struct, moving the owner whole afterwards gives P0907. The low
priority fix is to diagnose `ops.pat.linear` at the pattern.
