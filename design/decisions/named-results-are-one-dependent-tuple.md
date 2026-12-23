# Agent, on Nikhil's deferral: a function's named results are one dependent tuple in every function, so a body returns the whole tuple and no result type is special

- **Aliases:** —
- **Date (UTC):** 2026-12-23
- **Rules or area:** `fn.result.logical`, `fn.contract.return`, `core.check.call`, `core.check.return`, `core.check.trait`
- **Source:** thread "Build using blocks and Lend end to end". Nikhil, 2026-12-23 02:22Z: "I'd defer to you but I do want this solved well and systematically", asking for `Scope` and `ScopeMut` usable by any user type. The options were: one dependent tuple, as RFC 0081 says (chosen); a separate notion of keys, inferred from the returned value (the earlier draft of RFC 0077).
- **Serves:** one rule for `std` and user code; any user type can implement `Scope`
- **Recorded in:** RFC 0077, L2, L3 and L5 in `issues/logical-results-from-bodies.md`
- **Audit:** —
