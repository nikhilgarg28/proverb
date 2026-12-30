# A rewrite's proof keyword

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-19, accepting RFC 0086
- **Blocks:** RFC 0086; the parser, formatter and Lean reference parser changes for `rewrite .. by p;`, and the migration of existing rewrites
- **Rules:** `logic.eq.replace`, `syntax.stmt`, `syntax.lex.contextual`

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

### 2026-12-19, review

A fresh review of the draft found: a `prove!` proof or a quantifier at
the end of the right side would take the rewrite's `by` in today's parser
(the rule and the build step now say they do not); `prove!(..)` and
`unfold!(..)` were not stated to be postfix proofs (now stated); the
amended rules were missing from the Rules table; the migration list
missed spec chapters 30, 39 and 84, `.rs` and `.json` sources, a type
checker message and the P0312 page (now listed by PR); the fix-it for a
non-postfix proof would not parse (it now adds parentheses); missing
cases for `by _`, a quantifier, a proof on the left side and `by` as a
name (added). All fixed in RFC 0086.

### 2026-12-19, accepted

The owner accepted RFC 0086 (16:08 UTC) and asked for the build. R3 is
decided: accept. Every question is decided, and the issue closes.

### 2026-12-19, the error's code

Starting the build, P0017 was found: the parser's code for a spelling
Proverb no longer has. The owner chose it for `rewrite .. using p;` in
place of a new P0024 (16:27 UTC). RFC 0086 says P0017, and the planned
P0024 page is gone.
