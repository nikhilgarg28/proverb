# An argument `&x` lends what `x` leads to through `Deref` where the parameter's type asks for it, for every type that implements the trait

- **Aliases:** —
- **Date (UTC):** 2026-12-25 22:04Z
- **Rules or area:** `ops.deref`, `ops.deref.dot`, `values.modes.call-site`; `ops.deref.trait`, `ops.deref.argument` (proposed)
- **Source:** Owner, thread "Design how consts should behave", answering "Shall I write it as its own small RFC, and use `greet(&NAME)` in RFC 0138?"
- **Serves:** —
- **Recorded in:** RFC 0148 (draft), issue deref
- **Audit:** Changes the last part of `ops.deref.dot`, that an argument is written `*r`, for a marked argument. Replaces the exception for `Static` that RFC 0138 had proposed
