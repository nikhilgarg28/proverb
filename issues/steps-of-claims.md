# Four more trusted functions on claims

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0174, accepted 2026-12-27
- **Blocks:** merging the build of atomics and `Arc` (milestone M4 of RFC 0134)
- **Rules:** `corp.trait`, `corp.claim`, `env.birth`

## Question

The build of `Arc` needs four trusted functions that no accepted text names: a claim to nothing can be made and given
up, an exchange may use a claim that is only lent, and a lent claim to a state lends its stake. Shall RFC 0174 add
them?

1. **Accept RFC 0174.** They join the list of what is trusted. No accepted program changes.
2. **Leave them out.** `Arc` then carries a claim to nothing through all its functions, and `clone` can't be written
   for a borrowed handle.

**Recommendation:** 1.

## Log

- 2026-12-27: written while building `Arc`, where all four are used.
- 2026-12-27: a fresh reader tried to misuse the four functions and found no way. Its findings were gaps in the text:
  `corp.claim` and `env.birth` didn't mention them, the change to RFC 0168 wasn't named as one, and a rejected example
  tested an older function. All corrected. The first three are now proved in the Lean model by the build.
- Not checked: code on an ARM CPU, and loans shared by threads in the Lean model.
- 2026-12-27: the owner accepted RFC 0174.
