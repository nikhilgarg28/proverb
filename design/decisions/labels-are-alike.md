# Labels in asm code and in ordinary code are alike but for the jumps they allow: an unused one is a warning, and a contract on one is optional

- **Aliases:** —
- **Date (UTC):** 2026-12-25 03:48Z
- **Rules or area:** `asm.label`; `ops.loop.label` (RFC 0097, proposed)
- **Source:** the owner, in the thread on loop labels: "Can we make them more similar except what kind of jumps are allowed? For instance what if we gave optional needs to both? What if labels being unused was error or warning in both etc" (03:11Z), and "This looks okay to me especially if labels can go to arbitrary blocks" (03:48Z) to an answer with a warning in both. That entries of an asm label's `needs` may have names follows from [every implicit fact can be named](every-implicit-fact-nameable.md)
- **Serves:** —
- **Recorded in:** chapter 121; [asm-code](../../issues/asm-code.md)
- **Audit:** —
