# Should a library be able to supply a lossless logical view?

- **Kind:** decision
- **Status:** open
- **Blocks:** implicit views at logical arguments, methods and indexing
- **Rules:** `logic.project`, `logic.project.use`, `types.logical.snapshot.closed`

## Question

Should the compiler recognize a single logical view chosen by a checked
trait implementation? [RFC 0186](../design/rfcs/0186-logical-project.md)
recommends the strict injectivity law, ordinary lookup first and at most
one projection per argument or receiver. Rejecting this would keep
explicit `projection()` calls. Chaining could introduce cycles and ambiguous
targets. A separate slice proposal must identify the compiler-owned
view for a closed snapshot.

## Log

### 2026-12-29

The explicit code for a generic bounded list established injectivity by
substitution. A view that forgot an independent tag failed.
