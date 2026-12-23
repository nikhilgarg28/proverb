# Closure-typed parameters guarantee immediate use and generic values may escape

- **Aliases:** —
- **Date (UTC):** 2026-12-21
- **Rules or area:** fn.closure.second-class, fn.capture.storage
- **Source:** Owner, Codex thread on iterator callbacks, choice B, 2026-12-21
- **Serves:** —
- **Recorded in:** [Iterator callbacks](../../std/iter/README.md)
- **Audit:** Extends [direct captures](direct-captures.md). A signature with a closure parameter accepts direct loans for the call. An ordinary generic parameter requires a storable value even if the implementation only invokes it. A captured reference value remains subject to its own lifetime and permission requirements.
