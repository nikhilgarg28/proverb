# How much of specialization and lowering should the compiler validate?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance and implementation of RFC 0090
- **Rules:** `lowering.dispatch`

[RFC 0090](../design/rfcs/0090-lowering-validation.md) proposes checking
dispatch while lowering still knows the meaning of each operand. All
three choices are open. Accepting the draft as written would settle
them as follows.

| Choice | Recommendation | Cost of the other choice |
|---|---|---|
| D1. How much must the first validator establish? | Preserve generic call targets, evidence arguments and member selection through linking. Keep the traversal, data arguments, control flow, representation and backend trusted. | A proof of whole-body equivalence would also cover reordered effects and wrong values. It needs a semantics and reasoning about state well beyond dispatch. |
| D2. What does specialization produce? | Feed choices into checked constructors during lowering. Keep a local reference only where a choice cannot be read from the emitted operation. | An independent verifier of arbitrary final IR must reconstruct pointer origins or receive a much larger certificate. The small design instead restricts which transformations can cross this boundary. |
| D3. When is the check mandatory? | All profiles and backends. Reuse only unchanged, validated in-memory bodies. Recheck relocations on relink. Stop publication on disagreement. | Debug-only checks leave release-only mistakes exposed. Silent fallback hides compiler defects. Revalidating every unchanged body penalizes incremental builds. |

The design assumes Core can expose checked application identities, including
child evidence. RFC 0089 is the preferred route. Its dictionary identity
must preserve distinct applications of a family. This prerequisite blocks
enforcement, not review of the design.

## Log

### 2026-12-19

Drafted at the owner's request for a small, cheap validator after the
repeated-bound dispatch failure fixed by #325. No acceptance recorded.
