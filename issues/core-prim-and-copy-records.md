# Wrapping conversion values and logical values as Copy (RFC 0075)

- **Kind:** decision
- **Status:** open
- **Blocks:** the build PR for wrapping conversion values; `pr-check` on later PRs that touch chapter 13
- **Rules:** `core.check.prim`, `core.ctx.own.cell`

## Decisions

| # | Question | Decision |
|---|---|---|
| R1 | May a wrapping integer conversion that can fail give the low `W` bits in the shapes RFC 0075's table states? | Open. Recommendation: yes. Without it std's `truncate` contracts can't be proved, and the shapes are the ones std writes. |
| R2 | Is a proof or logical value other than a permission Copy in the core? | Open. Recommendation: yes. It holds nothing, and `types.class.copy` already lets a `Copy` type hold such fields (`std::lifetime::Ref`). |

## Log

- 2026-12-13: opened with RFC 0075 (draft). The first wrapping values
  (commit 707839f3c, agent 4) and logical values as Copy (bae59c0fb,
  agent 2) were build calls without an owner decision; this asks for one.
