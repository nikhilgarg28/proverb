# When does copying an enum payload consume the enum?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [owner decision, 2026-12-31](https://github.com/nikhilgarg28/proverb/pull/1239#issuecomment-8273149380)
- **Blocks:** the wording of `values.match.move` in RFC 0235
- **Rules:** `values.match.move`

Should a by-value binding consume a `!Discard` enum when every payload
field is plain? [RFC 0235](../design/rfcs/0235-plain-enum-payloads.md)
recommends recording the existing behavior. Keeping the enum intact
instead would reject callers that end the match with no further use.
The nested tuple question stays with [#1229](https://github.com/nikhilgarg28/proverb/issues/1229).

## Log

- 2027-01-01: Opened after [the review of #1214](https://github.com/nikhilgarg28/proverb/pull/1214#issuecomment-8271454045). Both examples returned 42 in dev and release.
