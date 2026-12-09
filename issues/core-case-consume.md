# Ending an enum value in an arm with no payload

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0034 on 2026-12-09, recorded on PR #139; K2 is left to a future proposal
- **Blocks:** drops of enum values in elaboration (RFC 0034 build)
- **Rules:** `core.check.case`, `elab.table`

A by-value `case` moves its scrutinee only in arms that bind a payload
field, so in an arm for a variant with no runtime payload a non-plain enum
value stays whole and nothing can end it: `end` needs a plain type, and a
drop of it is the same `case` again.

## K1: how Core ends the value in such an arm

- (a) An arm written with a binder list moves the scrutinee, even an
  empty list: `V() =>`. `V =>` leaves it.
- (b) `end x` accepts `x` when a fact says its value is a variant with no
  payload that needs a drop.
- (c) A by-value `case` moves its scrutinee in every arm.

Recommended: (a). It keeps today's rule for arms with a payload, writes
the move in the program, and needs no proof search in `end`.

Decided: (a).

## K2: a by-value match that moves on some paths only

`match m { Just(x) => .., Nothing => .. }` on a non-plain `m` moves `m` in
one arm only, and `values.open.join` rejects it (P0305, no run-time drop
flags). Options include: elaboration writes `Nothing() =>` whenever every
other arm leaves the scrutinee moved; a surface rule that a by-value match
moves its scrutinee in every arm; or no change. Left open: a surface
question for its own proposal. RFC 0034 does not change it.

## Log

### 2026-12-09, project thread

Found while building enum drops in elaboration: `fn ignore<T>(m:
Maybe<T>) {}` has no Core translation. K1 put to the owner with (a)
recommended; RFC 0034 drafts (a).

### 2026-12-09, RFC 0034 review

A fresh adversarial review found 10 issues, all addressed: the one-path
match example is a P0305 reject (K2 recorded); a moving arm takes the
payload's permissions into `L`; `!Discard`, `Drop`, nested, loop and
overwrite cases are stated or exemplified; the spec text spells out the
binders, ends and join; printers and IR lowering are in the plan; the
notation follows the grammar. RFC marked proposed.

### 2026-12-09, K1 decided

The owner chose K1 (a) (05:52 UTC), after an explanation that `V()`
takes the value apart with no fields to bind and so moves it, while `V`
only tests the tag. K2 stays open.

### 2026-12-09, accepted

The owner accepted RFC 0034 (2026-12-09, 05:56 UTC) with K1 (a). K2 is
not part of it.
