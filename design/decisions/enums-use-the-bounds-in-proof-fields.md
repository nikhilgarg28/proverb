# An enum uses the bounds that the compiler reads in proof fields, and there is no attribute to declare them

- **Aliases:** —
- **Date (UTC):** 2026-12-31 00:07Z, 00:18Z
- **Rules or area:** `layout.spare`, `layout.spare.read` (RFC 0219)
- **Source:** the owner in the project chat: "it's such a rare thing that no one will do this and will leave optimization behind", "we don't need to do proof search - we just look at fields of struct and see if any places a bound on value of other field(s)", and "yep sg" to leaving the attribute out
- **Serves:** —
- **Recorded in:** RFC 0219
- **Audit:** new; changes RFC 0212, whose `#[spare(..)]` goes. The text of RFC 0219 is not accepted yet
