# A rewrite's proof keyword

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0086; the parser, formatter and Lean reference parser changes for `rewrite .. by p;`, and the migration of existing rewrites
- **Rules:** `logic.rewrite`, `syntax.stmt`

## Scope

`rewrite t => u using p;` names its proof after `using`, while every other
proof slot uses `by` (`logic.prove`, `ops.by`), and `using` also enters a
scope (`ops.using`). [RFC 0086](../design/rfcs/0086-rewrite-by.md)
spells a rewrite's proof `by p`.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| R1 | Does the old `using` keep working for a while? | (a) no: a hard switch, `using` after a rewrite is error P0024 with a fix-it to `by`, and one build PR migrates every use; (b) both accepted for a period, `using` warned, removed later | (a) |
| R2 | What may follow a rewrite's `by`? | (a) the proof of `ops.by`: a postfix proof, `_`, `compute` or `linear`; (b) any expression, as after `using` today | (a) |
| R3 | Accept RFC 0086? | accept; reject | accept |

## Log

### 2026-12-19, project thread "Replace rewrite's using with by"

The owner asked for an RFC replacing `using` with `by` in `rewrite`
(06:49 UTC). On decision cards he chose R2 (a), the proof of `ops.by`
(06:52 UTC), and R1 (a), a hard switch with a fix-it and no period of
both (06:52 UTC). A scan of `main` at d86e2f6 found 2,449 rewrites with a
proof after `using` in `.prvb` files, all already of the form of
`ops.by`. R3 is open.
