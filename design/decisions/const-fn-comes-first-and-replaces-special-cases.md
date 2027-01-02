# `const fn` is built on its own and first, before blanket impls and macros; atomics, locks and the like use it, and every special form for them goes

- **Aliases:** —
- **Date (UTC):** 2027-01-01 16:38Z
- **Rules or area:** `static.made`, `static.shared`, `static.lazy` (proposed)
- **Source:** Nikhil, project chat: "Let's separate const fns separately which can go earlier. For that one, let's add keyword 'const fn' and use that for Atomics, Mutex etc and remove all special casing. [..] Finally, const fn pr goes first, then blanket impl and then macro."
- **Serves:** issues/constant-functions.md
- **Recorded in:** RFC 0243
- **Audit:** The form `static NEXT: Atomic<u64> = 0;` of RFC 0134 and of the first draft of RFC 0241 isn't built
