# When does copying an enum payload consume the enum?

- **Kind:** decision
- **Status:** open
- **Blocks:** the wording of `values.match.move` in RFC 0235
- **Rules:** `values.match.move`

Should a by-value binding consume a `!Discard` enum when every payload
field is plain? [RFC 0235](../design/rfcs/0235-plain-enum-payloads.md)
recommends recording the existing behavior. Keeping the enum intact
instead would reject callers that end the match with no further use.
The nested tuple question stays with [#1229](https://github.com/nikhilgarg28/proverb/issues/1229).
