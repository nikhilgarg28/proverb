# A development build checks every rule of `inline` and `become`; it makes a normal call at `inline`, and a real tail call at `become`

- **Aliases:** —
- **Date (UTC):** 2026-12-25 04:02Z
- **Rules or area:** `call.inline`, `call.become` (proposed)
- **Source:** the owner, in the thread on low-level control: "I think we should consider inline and become in dev builds - at least checking if not full code gen". The RFC keeps the call at `inline`, so that an edit of a function does not compile its callers again
- **Serves:** —
- **Recorded in:** RFC 0126; [call-qualifiers](../../issues/call-qualifiers.md)
- **Audit:** —
