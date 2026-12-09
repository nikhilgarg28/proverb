# Ending an enum value in an arm with no payload

- **Kind:** decision
- **Status:** open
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

## Log

### 2026-12-09, project thread

Found while building enum drops in elaboration: `fn ignore<T>(m:
Maybe<T>) {}` has no Core translation. K1 put to the owner with (a)
recommended; RFC 0034 drafts (a).
