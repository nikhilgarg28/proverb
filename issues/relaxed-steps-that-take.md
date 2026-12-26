# When may a `Relaxed` step take a claim?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0160, accepted 2026-12-26
- **Blocks:** atomics whose steps are proved (step 3 of RFC 0134's build)
- **Rules:** `mach.atomic.step`, `corp.apart`

## Question

Is [RFC 0160](../design/rfcs/0160-relaxed-steps-that-take.md) accepted? RFC 0134 lets a step take a claim without an
acquire if the claim "says nothing new". A thread that does so twice can race with another one. RFC 0160 asks instead
that the step could take the same claim whatever deposit lay there.

**Recommendation:** accept it. `Arc::clone` stays `Relaxed`, and with the new clause a theorem in the
Lean model says that conflicting accesses are ordered. The RFC lists what the theorem assumes. The alternative is to allow no such step at all, which makes `Arc::clone` slower on ARM.

## Log

- 2026-12-26: found while proving RFC 0134's rules in the Lean model. The counterexample and the theorem are in
  the model's pull request.
- 2026-12-26: proving `corp.apart` for the Heap showed that the rule asked for two things the Heap can't show. RFC
  0160 repairs that as well.
- 2026-12-26: the owner accepted RFC 0160 ([record](../design/decisions/rfc-0160-accepted.md)).
