# Nikhil: a trait value that carries a permission is an ordinary trait value whose hidden type is Phantom (built with AnyMk, opened with OpenAny, Phantom when its body and every binder bound are Phantom, so it erases). Core's held trait-value forms (AnyHold, take/put of an Any) are deleted and the dyn-held litmus cases rewritten

- **Aliases:** —
- **Date (UTC):** 2026-12-18 08:29Z
- **Rules or area:** Core core.any.held; RFC 0080 slice 5
- **Source:** coordinator card (numbered D148 on the M1 landing line, a number main had already given another decision)
- **Serves:** P1
- **Recorded in:** PR #242
- **Audit:** —
