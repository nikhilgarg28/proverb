# A function that a lane calls has the attribute `#[lane]`, also within one package; it is not a qualifier such as `open`

- **Aliases:** —
- **Date (UTC):** 2026-12-26 10:52Z, 10:53Z, 23:49Z
- **Rules or area:** `lanes.mark`, `syntax.attr` (proposed)
- **Source:** the owner, in the thread on native SIMD types: "`open` in logic mean that external code can literally see the body whereas here we simply put a constraint. I think maybe we should just put an attribute on this fn that is understood by compiler?", "Yep" to the rule that only such functions can be called, and "Okay good" to what `#[lane]` functions take and give
- **Serves:** —
- **Recorded in:** RFC 0167 (draft); [lanes](../../issues/lanes.md)
- **Audit:** —
