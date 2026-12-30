# May a pattern consume a whole array of known length?

- **Kind:** decision
- **Status:** open
- **Blocks:** implementing RFC 0208
- **Rules:** `ops.pat.array.whole`, `ops.pat.array.skip`, `values.element.move`

## Question

Should a pattern take all parts of an owned array together?
[RFC 0208](../design/rfcs/0208-whole-array-patterns.md) proposes this for
known lengths, retaining the indexed-move prohibition and requiring
discard for skipped parts. Borrowed bindings have no need for this rule.

## Log

### 2026-12-29
Raised during the third review of PR #923. The owner requested a separate
proposal for whole-array consumption and a separate build for borrowing.
