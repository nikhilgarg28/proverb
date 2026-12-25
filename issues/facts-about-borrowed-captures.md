# How does a fact about a borrowed value reach a closure's body?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0136](../design/rfcs/0136-places-with-proofs.md), accepted 2026-12-25
- **Blocks:** facts in a closure's list that are about something the closure borrows, such as `@(i < xs.len())` with `&xs`
- **Rules:** `values.place.tuple`, `core.check.call`, `fn.capture.fact`

## Question

A closure's borrowed captures reach its body as one tuple of places. May such
a tuple carry proofs about its places, as
[RFC 0136](../design/rfcs/0136-places-with-proofs.md) proposes?

## Options

1. **A tuple of places carries proofs.** One form of argument in Core gets a
   list of proofs, checked by the rule for tuples by value. Recommended.
2. **A condition on each call of the closure.** Core stays as it is. A function
   that takes a closure by a written bound has to ask its caller for the proof
   and pass it on.
3. **Only facts about values the closure owns.** Core stays as it is, and a
   closure can't rely on a fact about a slice that it borrows.

## Log

### 2026-12-25, raised

Found while building RFC 0123.

### 2026-12-25, accepted

The owner took option 1.
