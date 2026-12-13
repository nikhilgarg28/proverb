# Decisions recorded during the subset build (RFC 0074)

- **Kind:** decision
- **Status:** open
- **Blocks:** landing the integration branch (`pr-check`)
- **Rules:** `types.class.copy`, `types.slice`, `core.check.len`, `values.match.move`, `values.open.join`, `core.check.join`, `core.check.drop-def`, `core.check.accessor-def`, `core.check.select`, `core.check.trait`, `core.ctx`, `core.syntax.decls`, `core.syntax.terms`

## Decisions

| # | Question | Decision |
|---|---|---|
| L1 | Does the specification text of the rules RFC 0074 lists say what was decided? | Open: the owner accepts or corrects RFC 0074. |

## To cite

- `core.check.accessor-def`: the decision behind "components yielded with one exclusive are apart" (commit d53f40b6b).
- `core.check.select`: the decision or RFC behind `select` on a union by value (commit b3a6a2aab).
- `core.check.trait`: the decisions behind the selection, coherence and witness text.

## Known gap

`impl<T: Copy> Drop for Wrap<T>` for `struct Wrap<T> { x: T }` builds:
the front end does not report a `Drop` implementation whose bounds differ
from the type's. A user error belongs in the type checker; its rejection
example waits for it.

## Log

- 2026-12-13: opened with RFC 0074 (draft).
