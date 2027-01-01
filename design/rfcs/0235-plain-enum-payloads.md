# RFC 0235: Copying a plain payload from a linear enum

- **Status:** accepted
- **Decision:** [owner decision, 2026-12-31](https://github.com/nikhilgarg28/proverb/pull/1239#issuecomment-8273149380)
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

In a by-value match whose scrutinee is an enum, if any arm moves out
a payload field or binds a payload field of a `!Discard` enum whose
payload fields are all plain, every arm that names a variant takes the
enum apart and consumes it. An arm with only `_` or a name for the
whole value keeps the enum whole. If no arm moves or binds such a
field, the enum stays in place.

For example, after `Seat::Row(n)`, the arm `Seat::Stand => end(s)`
uses an already consumed seat. With `_ => end(s)` the call is valid
and required on that path. The same distinction applies when another
arm moves a field with a destructor.

## Rules

| Rule | Examples |
|---|---|
| `values.match.move` | `litmus-packages/plain-enum-payloads/wildcard-use.accept.json`, `litmus-packages/plain-enum-payloads/wildcard-forget.reject.json`, `litmus-packages/plain-enum-payloads/named-reuse.reject.json` |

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

## Prior art

In Rust, a `match` that binds only `Copy` payloads leaves the enum
usable. Rust has no `!Discard` values, so it has no corresponding
obligation to consume the enum.

## Unresolved questions

[The wording decision](../../issues/plain-enum-payloads.md) concerns
only direct enum scrutinees. [#1229](https://github.com/nikhilgarg28/proverb/issues/1229)
tracks the tuple case separately.
