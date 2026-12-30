# RFC 0203: Plain locals with different join shapes

- **Status:** accepted
- **Issue:** issues/plain-partial-join-shapes.md
- **Supersedes:** none

## Summary

An owned, unborrowed plain local may arrive at a join whole, partly moved
in any shape, or moved-out. When its shapes differ, the entire local is
unavailable after the join. A mutable local can be assigned a new whole
value. This records the owner's December 30 decision and the compiler's
existing behaviour. [Decision](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210415035)

## Motivation

The old wording names only whole and moved-out arrivals. That leaves a
plain pair whose arms each move a different field outside the documented
exception, even when the program never uses the pair after the join.

## Design

Suppose `p` is a plain pair whose fields move by value. One arm consumes
`p.a` and another consumes `p.b`. Both arms can reach the join, and
neither field can be read there. The same applies when one arm does nothing
or consumes the entire pair. A whole assignment to a mutable `p` makes
both fields available. The same rule applies at a loop's exits.

When all arrivals have one shape, the ordinary join rules retain that
shape. Where the local is nonplain, differing partial shapes are rejected.
The existing whole-versus-moved-out cleanup for a nonplain local still
drops it on paths that retain it. A loop back edge must agree with the
head. The existing Core restriction on retaining a partial shape after
a loop still applies.

## Rules

| Rule | Examples |
|---|---|
| `values.open.join` | `litmus/values-open/plain-partial-joins.accept.prvb`, `litmus-packages/plain-partial-joins/plain-partial-join-read.reject.json`, `litmus-packages/plain-partial-joins/nonplain-partial-join.reject.json` |
| `core.check.join` | `litmus/values-open/plain-partial-joins.accept.prvb`, `litmus-packages/plain-partial-joins/plain-partial-join-read.reject.json`, `litmus-packages/plain-partial-joins/nonplain-partial-join.reject.json` |
| `core.check.loop` | `litmus/values-open/plain-partial-joins.accept.prvb` exercises the exit rule |

## Interactions

There is no runtime drop flag and no new authority. The join records the
local as unavailable and supplies no fact about its former fields. This
changes no existing decided example.

## Alternatives

Rejecting all differing partial shapes would disallow today's plain-local
programs even when the local is never used again. Retaining an individual
field across differing shapes would need a more detailed merge and
would let a program retain access that this decision denies.

## Prior art

Rust also tracks partially moved locals and restricts uses of the whole
value. Proverb's existing merge of whole and moved-out paths provides
the mechanism used here. [Rust By Example](https://doc.rust-lang.org/rust-by-example/scope/move/partial_move.html)

## Unresolved questions

None for this rule. The shared Lean model implementation is reviewed
with milestone 4. [Implementation](https://github.com/nikhilgarg28/proverb/pull/1035)
