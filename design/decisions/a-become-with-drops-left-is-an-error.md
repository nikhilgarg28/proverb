# A `become` that would leave a value still to be dropped is an error, and nothing is dropped before it silently

- **Aliases:** —
- **Date (UTC):** 2026-12-25 03:07Z
- **Rules or area:** `call.become.rest` (proposed)
- **Source:** the owner, in the thread on low-level control: "I'm always happy for it to be an explicit error - that said, we have agreed upon drop order rules in the last couple of days in a few places [..] so if that works cleanly here, that can also be done". The agreed rules (`mach.assign`, RFCs 0100 and 0114) do not cover a call that ends a function, and dropping first would give `become f(..)` another order than `return f(..)`, so the error stays. It can be relaxed later without a change to accepted programs
- **Serves:** —
- **Recorded in:** RFC 0126; [call-qualifiers](../../issues/call-qualifiers.md)
- **Audit:** —
