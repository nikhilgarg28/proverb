# Enums, tags and fields without a `repr` take the space that Rust gives them, with no limits that Rust doesn't have, and the compiler relies on proofs for declared spare values

- **Aliases:** —
- **Date (UTC):** 2026-12-30 17:29Z, 17:37Z
- **Rules or area:** `layout.enum`, `layout.spare`, `layout.order` (RFC 0212)
- **Source:** the owner in the project chat: "I'm okay with us relying on proofs. I'm not happy with restrictions that don't exist in rust like only variant holding data", then "Yes please do. Also build an implementation plan" to an RFC for the full rule, small tags included, with the order of fields as step two
- **Serves:** —
- **Recorded in:** RFC 0212
- **Audit:** new; changes the tag rule of RFC 0112 and one line of RFC 0111. RFC 0212 was accepted later that day
