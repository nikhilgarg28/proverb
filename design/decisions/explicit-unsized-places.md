# Require explicit `?Sized` for parameters that can name unsized places

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** `types.param.type`, `types.static`, `core.ctx.unsized`
- **Source:** Owner in the review of #949, “Yes, bring forward explicit `?Sized`, with sized defaults”
- **Serves:** —
- **Recorded in:** [RFC 0191](../rfcs/0191-unsized-places.md) and [the decision](../../issues/borrowed-trait-arguments.md)
- **Audit:** Makes the [borrow-only exception](borrow-only-trait-arguments.md) explicit. The same default applies to trait receivers, ordinary parameters and associated types. The fixed extent of a live loan from RFC 0176 does not change.
