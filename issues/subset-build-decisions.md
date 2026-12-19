# Decisions recorded during the subset build (RFC 0074)

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0074, with L2, on 2026-12-13
- **Blocks:** nothing
- **Rules:** `types.class.copy`, `types.slice`, `core.check.len`, `values.match.move`, `values.open.join`, `core.check.join`, `core.check.drop-def`, `core.check.accessor-def`, `core.check.select`, `core.check.trait`, `core.ctx`, `core.syntax.decls`, `core.syntax.terms`

## Decisions

| # | Question | Decision |
|---|---|---|
| L1 | Does the specification text of the rules RFC 0074 lists say what was decided? | Yes: the owner accepted RFC 0074 on 2026-12-13 (07:42Z). |
| L2 | May Core `select` a union's variant by value, moving the payload's fields into the binders (`core.check.select`)? | Yes, accepted by the owner with RFC 0074 on 2026-12-13. Rationale: it is how a union is read without a tag, and the erasure stores no tag. Built in b3a6a2aab, peer-reviewed by agent 3, logged in review-log/agent1-syntax.md. |

## To cite

- `core.check.trait`: the decisions behind the selection, coherence and witness text.

## Known gap

`impl<T: Copy> Drop for Wrap<T>` for `struct Wrap<T> { x: T }` builds:
the front end does not report a `Drop` implementation whose bounds differ
from the type's. A user error belongs in the type checker (agent 2 will add it,
Lean first); its rejection example waits for it.

## Log

- 2026-12-13: opened with RFC 0074 (draft).
- 2026-12-13 07:42Z: the owner accepted RFC 0074, including L2.
- 2026-12-13 08:17Z: agent 3's citations for the rows RFC 0074 left to the
  build. `values.open.join` was also widened by the owner's 2026-12-12
  06:13Z join decision (option A). `core.ctx` also gained the held entry
  kind from the owner's 2026-12-13 01:32Z choice (RFC 0071). In
  `core.syntax.decls`, admitting logical declarations first was a logged
  build call, not a separate owner decision. `core.syntax.terms` follows
  the owner's 2026-12-09 direction for the subset (enums, proof and
  permission fields, recursive logical enums). `core.check.trait`: logic
  trait members as a witness record (owner, 2026-12-09); interfaces over
  model types (owner, 2026-12-09 20:56Z); generic witnesses instantiated
  at selection (owner, 2026-12-13 03:58Z); index parameters, with
  lifetimes as a plain Core index (owner, 2026-12-11); selection by form
  (RFC 0044, accepted 2026-12-09).
