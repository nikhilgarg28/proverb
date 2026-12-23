# May an implementation be bounded on an associated type?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0099; `ExactEquiv` for `Option` and `Result`
- **Rules:** `core.check.impl.founded`, `core.check.impl.founded.assoc`, `core.check.impl.founded.limit`

RFC 0044 (T7 in its issue) rejects `where I::Item: Show` on an
implementation, so that finding implementations always ends without a limit.
The owner agreed on 2026-12-23 to relax the rule: "Yep let's relax the rule.
Most important thing for me is that compile time shouldn't suffer". The
direction is decided. The questions below are its details.

| # | Question | Options | Recommendation |
|---|---|---|---|
| Q1 | What the limit counts | depth, as Rust; every projected bound met, in total | **Total.** It bounds the work, not only the longest chain: a depth limit of 128 with two bounds at each step allows 2^128 steps. |
| Q2 | The numbers | 1024 bounds and a goal of size 4096; others | **1024 and 4096.** Both are far above any type written by hand. They are part of the language, so that a package checks the same everywhere. |
| Q3 | May a package raise the limit | no; an attribute, as Rust's `recursion_limit` | **No.** Add it when a real program needs it. |
| Q4 | Associated types defined through `I::Item::Item` | keep RFC 0044's rule; relax with the same limit | **Keep.** Working out a type happens far more often than finding an implementation, and it stays free of any count. |

## Log

### 2026-12-23

RFC 0099 drafted.
