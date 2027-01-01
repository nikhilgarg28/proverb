# A function that constants may call is marked `const fn`, as in Rust, and the compiler's run of it is trusted for statics as a backend is

- **Aliases:** —
- **Date (UTC):** 2027-01-01 16:06Z
- **Rules or area:** `const.fn`, `const.fn.call`, `static.made` (proposed)
- **Source:** Nikhil, project chat: "I'm okay to include the keyword const. Ack the risk on binary - I assume that's no different from any other fn's code getting lowered into the binary?"
- **Serves:** issues/constant-functions.md
- **Recorded in:** RFC 0243 (draft)
- **Audit:** Will change "no `const fn`" of [RFC 0058](rfc-0058-const-generics.md) and "call no function" of [RFC 0138](constants-follow-one-set-of-rules.md) when RFC 0243 is accepted
