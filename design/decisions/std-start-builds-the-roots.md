# PROVISIONAL (agent, Worker C): std's trusted `start()` builds the roots `(Abort, Heap, Globals)`; when `main` or a `#[test]` takes roots, the host calls a generated entry that calls `start` and passes each root by value; the trust report lists the roots `main` takes. Open: user code can call the `pub` trusted `start` and so forge roots

- **Aliases:** —
- **Date (UTC):** 2026-12-18 12:00Z
- **Rules or area:** fn.entry.roots, trust.import.roots.give
- **Source:** RFC 0080 D7 build, M1-814 (numbered D152 on the M1 landing line, a number main had already given another decision)
- **Serves:** —
- **Recorded in:** PR #242 (notes only)
- **Audit:** —
