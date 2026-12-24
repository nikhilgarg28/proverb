# Agent, on Nikhil's deferral: a name put in for a signature's parameters is never taken for one the signature binds, and a Core signature binds each name once

- **Aliases:** —
- **Date (UTC):** 2026-12-23
- **Rules or area:** `core.check.trait`, `core.check.call`, `core.syntax.functions`
- **Source:** thread "Build using blocks and Lend end to end", on Nikhil's deferral of 2026-12-23 02:22Z. An independent review found an implementation accepted at the wrong index because its own index had the name of the member's parameter. The options were: rename the captured binders when a signature is instantiated (chosen); bound variables without names in signatures, a larger change to Core's syntax; rejecting equal names in the source, which would make a library's private names part of its interface.
- **Serves:** soundness of generic code; a trait's binder names stay private to it
- **Recorded in:** RFC 0077
- **Audit:** the Lean kernel cases `signatureNameCases`; for struct field names see [field-names-are-never-captured](field-names-are-never-captured.md)
