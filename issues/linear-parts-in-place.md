# When may a pattern ignore a linear part?

- **Kind:** decision
- **Status:** open
- **Blocks:** adopting the wording and revised expectations in RFC 0223
- **Rules:** `ops.pat.linear`, `ops.pat.let-place`, `values.match.move`, `types.class.discard`, `types.param.discard`

## Question

Does [RFC 0223](../design/rfcs/0223-linear-parts-in-place.md) draw the
boundary in the right place? It permits ignoring a linear part that stays
available for consumption. The current blanket prohibition in RFCs 0207
and 0209 would also forbid the tag-only matches used in generic code.

## Log

### 2026-12-30 (US Pacific)

Nikhil decided on 30 December (US Pacific) that a pattern may ignore a linear part that stays in the original value, and that the value still has to be used.

[Decision](https://github.com/nikhilgarg28/proverb/pull/1149#issuecomment-8248183542)
