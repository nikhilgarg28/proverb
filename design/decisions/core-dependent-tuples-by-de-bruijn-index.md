# PROVISIONAL (agent, Worker B with A and E): Core encodes dependent tuples (RFC 0081) by de Bruijn index, as M1-321 record shapes do, so tuple types compare syntactically and need no names. `Ty::Tuple.proofs` marks proof components, which the snapshot keeps as Proof shapes and the model leaves out. A tuple whose kept component's model depends on an earlier component has no model; the dependent-model case is left for later rather than encoded now

- **Aliases:** —
- **Date (UTC):** 2026-12-18 10:21Z
- **Rules or area:** Core types.tuple.dependent; RFC 0081
- **Source:** thread "Build RFC 0080 in Core and erasure" (numbered D150 on the M1 landing line, a number main had already given another decision)
- **Serves:** P1
- **Recorded in:** PR #242 (M1-712)
- **Audit:** —
