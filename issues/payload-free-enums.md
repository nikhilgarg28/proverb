# May a named arm return the payload-free linear enum it matched?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Nikhil’s acceptance](https://github.com/nikhilgarg28/proverb/pull/1272#issuecomment-8276855076) of RFC 0239
- **Blocks:** implementation of RFC 0239
- **Rules:** `values.match.move`

[Nikhil decided](https://github.com/nikhilgarg28/proverb/issues/1266#issuecomment-8275725705)
that naming every variant consumes the enum. [RFC 0239](../design/rfcs/0239-payload-free-enums.md)
makes the enum unavailable before the selected arm body runs.
A borrowed match leaves it available.

## Log

- 2027-01-01 08:20 UTC: [Nikhil’s acceptance](https://github.com/nikhilgarg28/proverb/pull/1272#issuecomment-8276855076) settled the timing.
