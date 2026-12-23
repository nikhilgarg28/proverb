# A field may be read straight off a value that is not a place: `f()?.x` means `let t = f()?; t.x`

- **Aliases:** —
- **Date (UTC):** 2026-12-23 03:14Z
- **Rules or area:** `values.place.fresh`
- **Source:** project thread "Build try blocks and `?`", decision card, 12-23 03:14Z
- **Serves:** P1
- **Recorded in:** RFC 0100
- **Audit:** new; the owner chose that a field that is not `Copy` is moved out and the rest dropped, over allowing only `Copy` fields and over keeping the form an error
