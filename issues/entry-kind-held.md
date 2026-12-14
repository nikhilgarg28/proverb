# Entry kind over a type not yet known (RFC 0071)

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's choice of option 2, recorded below
- **Blocks:** nothing
- **Rules:** `core.entry.held`

## Decisions

| # | Question | Decision |
|---|---|---|
| E1 | What is a `needs` entry over a type parameter or associated type (`needs(&Self::Token)`) whose type a call or implementation may make a permission type or any other type? | Option 2, chosen by the owner on 2026-12-13 01:32Z in the thread "Fix Codex audit findings": the entry's kind follows its type once substituted (a permission, a logical value, or still opaque); no more types get the unit model. |

## Log

- 2026-12-12 23:41Z: the owner chose the unit model for permission types
  with no model of their own (`Abort`), on the way to this question.
- 2026-12-13 01:17-01:32Z: the owner asked whether requiring every
  permission to have the unit model needs special casing; the answer was
  that the kind of an entry over an unknown type is the real question, and
  the owner chose option 2.

### 2026-12-13, acceptance

The owner accepted RFC 0071 on 2026-12-13, after its build had landed on main.
