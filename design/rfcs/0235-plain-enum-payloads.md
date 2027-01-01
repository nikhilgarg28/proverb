# RFC 0235: Copying a plain payload from a linear enum

- **Status:** draft
- **Issue:** issues/plain-enum-payloads.md
- **Supersedes:** none

## Summary

Clarify when the by-value match in `values.match.move` takes an enum
apart. This records existing behavior and needs no compiler change.

## Motivation

```proverb
#[derive(!Discard)] struct Ticket { id: u32 }
#[derive(!Discard)] enum Seat { Row(u32), Stand }
#[derive(!Discard)] enum Mix { Num(u32), Tok(Ticket) }
```

Matching `Seat::Row(n)` copies a number, yet the caller can finish
without using the seat again. Matching `Mix::Num(n)` and ignoring
`Mix::Tok(_)` leaves the caller responsible for the whole value.

## Design

When the scrutinee itself is a `!Discard` enum, look at all variants.
If all fields are plain, a by-value payload binding takes the enum
apart even if the field is copied. A tag test alone binds no field.
For a mixed enum, a copy alone leaves the obligation in place. An
actual move still consumes the enum across arms as in RFC 0209.

## Reworded rules

| Rule |
|---|
| `values.match.move` |

## Rules

The two existing acceptance cases in `litmus/values-match/` are
`plain-payload-consumes-linear-enum.accept.prvb` and
`copy-preserves-mixed-linear-enum.accept.prvb`. Both returned 42 in
dev and release with the C backend. No verdict changes.

## Interactions

This specifies when the scrutinee remains in place for RFC 0223.
Borrowing, runtime layout, proofs and the trust model are unchanged.

## Alternatives

Keeping every copied enum would break the Seat example. Consuming
every such enum could lose the ticket in Mix.

## Unresolved questions

[The wording decision](../../issues/plain-enum-payloads.md) concerns
only direct enum scrutinees. [#1229](https://github.com/nikhilgarg28/proverb/issues/1229)
tracks the tuple case separately.
