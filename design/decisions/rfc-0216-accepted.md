# RFC 0216 is accepted: partial values are slots, and a trusted function gives the bytes of a filled one

- **Aliases:** —
- **Date (UTC):** 2026-12-30 22:59Z
- **Rules or area:** `partial.*`, `trusted.slot-image`
- **Source:** project thread on `Partible` and partial values, 12-30. On a core rule: "why do we need to add  core rules here? [...] couldn't we use a trusted fn that core trusts? Or maybe use transmute?". Asked whether to accept RFC 0216 with the trusted fn in place of the core rule: "yes I do"
- **Serves:** P3
- **Recorded in:** RFC 0216
- **Audit:** At the acceptance the trusted function was shown as a logical one with one direction. It became an erased function that gives both directions, like `never_wraps` of `std::sync`. An implementation of `Partible` also proves that the partial type has the size and alignment of the original
