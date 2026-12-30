# Accepted examples that take type arguments from the permissions in scope

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `fn.contract.find`, `gen.infer.known`

## Goal

The decided examples agree with the rule that a call never infers its generic arguments from the
`needs` entries in scope
([decision](../design/decisions/call-never-infers-generics-from-needs.md)).

## Observed

Four accepted examples call a generic function whose type parameter appears only in its `needs`,
and write neither the argument nor the entry:

- `litmus/fn-contract/mutable-primitive-requirements-variant-7.accept.prvb`
- `litmus/perm-deed/deed-contract-implicit-inputs.accept.prvb`
- `litmus/perm-deed/erased-deed-helpers.accept.prvb`
- `litmus/perm-deed/erased-deed-helpers-variant-3.accept.prvb`

The rejected variants beside them make the same calls and expect a later error. The compiler
reports `P0334` at the first such call, and `P0300` before RFC 0139 is built.

## Required behavior

Each of these programs writes the type argument (`relay<R, k, e>(data)`) or passes the entry after
`#`, and keeps its question and its verdict.

## Log

### 2026-12-25, thread "Build machine model, Box and Vec"

Found while building `gen.infer.known`.
