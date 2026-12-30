# Ignored fields in by-value match from an owned place

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0209](../design/rfcs/0209-ignored-fields-stay-in-match-places.md)
- **Rules:** `values.match.move`, `values.open.join`, `ops.pat.linear`

A by-value match keeps unbound struct and tuple fields in their original
owned places. Ordinary join rules apply after the match. [Issue #1042](https://github.com/nikhilgarg28/proverb/issues/1042)

## Log

### 2026-12-30

Nikhil confirmed the existing behavior for struct and tuple matches.
