# A tuple scope combines known shared and mutable requests into NeedsMut and keeps unknown overlap abstract

- **Aliases:** —
- **Date (UTC):** 2026-12-28
- **Rules or area:** `ops.using.needs`, `gen.scope.tuple`
- **Source:** the owner in the Lean grounding thread for PR #933, “Yes. Combine known overlap into `NeedsMut` alone. Keep the tuple projection abstract when overlap is unknown.”
- **Serves:** —
- **Recorded in:** [RFC 0183](../rfcs/0183-tuple-scope-needs.md), [chapter 150](../../spec/150-proposed-waiting-and-fibers.md), [scope-tuple-needs](../../issues/scope-tuple-needs.md)
- **Audit:** Consistent with [the two permission modes](borrowed-permissions-are-stated-in-two-types.md), [Merged](two-parts-may-need-one-permission.md) and [RFC 0150](rfc-0150-accepted.md). The held permissions stay separate.
