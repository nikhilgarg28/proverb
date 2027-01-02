# RFC 0244 is accepted: blanket implementations by header

- **Aliases:** —
- **Date (UTC):** 2027-01-01
- **Rules or area:** `gen.impl.no-blanket`, `gen.impl.coherence`, `mod.coherence`, `mod.method.clash`, `life.lend`, `gen.any.no-impl`, `core.check.impl.founded`, `core.check.impl.founded.assoc`, `core.check.trait.acyclic`, `core.check.evidence`, `core.check.trait`, `core.ty.assoc`
- **Source:** Nikhil in the [blanket impls project chat](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHJ2wMn9L3D9M8YAYUNV57Fg), relayed by Claude, “Yep I accept blanket impl rfc”
- **Serves:** —
- **Recorded in:** [RFC 0244](../rfcs/0244-blanket-impls.md), [issue blanket-impls](../../issues/blanket-impls.md). A blanket implementation belongs in its trait’s module. Plain trait bounds may only be on the implemented parameter, even when a bound on another parameter could not loop.
- **Audit:** Extends RFC 0044’s termination test and revises RFC 0089 G6 for named evidence at abstract receivers.
