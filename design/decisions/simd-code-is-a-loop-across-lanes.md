# SIMD code is an ordinary `for` with `across lanes`, which is an error if it can't become vector code

- **Aliases:** —
- **Date (UTC):** 2026-12-26 23:28Z, 23:38Z, 23:49Z; 2026-12-27 00:16Z, 00:35Z
- **Rules or area:** `syntax.pack`, `across.apart`, `across.own`, `across.total`, `lanes.body`, `lanes.reach` (proposed)
- **Source:** the owner, in the thread on native SIMD types: "Yep looking good", to loops that write their own elements in place; "I'm happy to use across"; "Okay good", to what a lane's body may contain; "Yes I'm okay with your three suggestions", to loops of any length, facts about elements written in place, and two dimensions as nested loops; and "yep", to totals, tables of 64 entries and more functions in `std::lanes`
- **Serves:** —
- **Recorded in:** RFC 0167 (draft); [lanes](../../issues/lanes.md)
- **Audit:** —
