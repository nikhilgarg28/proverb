# Agent, on Nikhil's deferral: only `enter` of `Lending` and `LendingMut` may return the key that `begin_shared` or `begin_mutable` gives; both stay private to `std::lifetime` and std is reviewed for it

- **Aliases:** —
- **Date (UTC):** 2026-12-23
- **Rules or area:** `std::lifetime`, ch10 `life.lend` (no change of text)
- **Source:** thread "Build using blocks and Lend end to end", under the same deferral (2026-12-23 02:22Z). The options were: a review rule for one module (chosen); stating the condition in the two signatures, which needs a redesign of lending.
- **Serves:** soundness: the loan's `Alive<k>` must be consumed while the place is held
- **Recorded in:** RFC 0077, L4 in `issues/logical-results-from-bodies.md`
- **Audit:** —
