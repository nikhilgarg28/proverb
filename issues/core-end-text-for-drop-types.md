# Say in Core's chapter that a value with a `drop` does not end opened

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0114 (PR #522)
- **Blocks:** nothing
- **Rules:** `core.check.end`, `core.check.return`, `core.check.drop-def`

## Question

Accept [RFC 0114](../design/rfcs/0114-core-ends-no-opened-drop-type.md)? It
puts two decided things into the text of chapter 13, and the Lean model and
the checker already follow both:

- An open place whose type implements `Drop` does not end (C8 in
  [core-open-struct-with-plain-fields](core-open-struct-with-plain-fields.md)).
- A `return` accepts the same open locals as `end` (reading 10 in
  [core-relations-readings](core-relations-readings.md)).

Recommended: accept.

## Log

### 2026-12-23

Raised after PR #466, which put the first part into the model and the checker.

### 2026-12-23, RFC 0114 accepted

The owner accepted [RFC 0114](../design/rfcs/0114-core-ends-no-opened-drop-type.md)
as written, on a decision card at 11:19Z.
