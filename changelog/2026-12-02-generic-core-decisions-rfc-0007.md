# Generic core decisions (RFC 0007)

2026-12-02

- Reconcile PR #44 with G1-G11 and G7a: checked contracts, laws, logical
  members and defaults, development dictionaries and release specialization.
- Require exact trait/implementation source signatures; retain declared
  contracts on concrete calls. Remove the draft's contract-adapter policy.
- Specify declared Copy/Discard evidence, independent structural coherence
  ignoring logical indices, full associated identity and Rust-style qualifiers.
- Retain index equalities before erasure, one-pointer function addresses and
  validated intrinsic bindings. Add no new trust or runtime ownership tracking.
- Require finite generic instantiation and terminating combined bound/type
  normalization. G8 uses size-change analysis, admitting receiver descent
  with compensating growth elsewhere; unknown projection sizes require a
  justified bound or rejection. The draft's fixed-argument rejection is withdrawn.
- Const generics and derive generation remain later build follow-ups. New
  litmus is paper coverage; this design change does not implement generics.

- Correct the default-body example to require a static proof, and select
  each trait application in a separately bounded helper in the associated-output
  mismatch example. Their rejection outcomes and error codes are unchanged.
