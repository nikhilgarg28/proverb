# Dependent pairs: values that carry their own proof

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0081, accepted by Nikhil on 2026-12-18
- **Blocks:** litmus 6a1c9e (fact after an if-join, M1-506); the build of RFC 0081
- **Rules:** `types.tuple`, `types.struct.dependent`, `values.open.dependent`, `fn.result.named`, `fn.contract.return`

Owner request (2026-12-16 15:42Z, joins thread): a value may carry its own
proof, `(r: T, @(P(r)))`, usable at joins, in search results, in collection
elements and in iterator items; `gives` may become sugar for returning one.
Designed alongside RFC 0080. The proposal is
[RFC 0081](../design/rfcs/0081-dependent-tuples.md).

## Decisions

| Id | Question | Recommendation | Status |
|---|---|---|---|
| P1 | Spelling | `(r: T, @(P(r)))`; names optional, scoped to the type; types equal up to names; read by position and by pattern | decided (Nikhil 2026-12-16 15:45Z) |
| P2 | Copy and move | As a struct with dependent fields: proof parts `Copy` + `Discard`; tuple `Copy` when its runtime parts are; assigning or `&mut`-borrowing a mentioned part opens the tuple | decided (Nikhil 2026-12-16 15:45Z) |
| P3 | Equality | `==` and the model leave proof parts out | decided (Nikhil 2026-12-16 15:45Z) |
| P4 | Names from outside | Earlier parts, logical names, parameters and immutable locals; a `mut` local or `&mut` parameter is rejected | decided (Nikhil 2026-12-16 15:45Z) |
| P5 | Joins | No inference: the tuple's type comes from an annotation, a result type or a generic argument | decided (Nikhil 2026-12-16 15:45Z) |
| P6 | `gives` | Explained as returning a dependent tuple, unpacked at the call; no behaviour change | decided (Nikhil 2026-12-16 15:45Z) |

## Log

- 2026-12-16 15:42Z: Nikhil chose dependent pairs over a join change (joins thread, litmus 6a1c9e).
- 2026-12-16 15:45Z: Nikhil agreed P1-P6 as recommended.
