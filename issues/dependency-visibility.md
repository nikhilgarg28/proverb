# Public and private package dependencies

- **Kind:** decision
- **Status:** open
- **Blocks:** package exposure checking; adoption of RFC 0001
- **Rules:** `mod.dependency.visibility`, `mod.dependency.exposure`, `mod.dependency.logical`, `mod.dependency.representation`, `mod.dependency.import`, `mod.dependency.identity`

## Question

Should Proverb adopt [RFC 0001](../design/rfcs/0001-dependency-visibility.md)
and its proposed rules and package examples?

| Decision | Recommendation | Alternative and cost |
|---|---|---|
| D1: private default and transitive public closure | A Boolean public attribute, false by default; compare actual exposure with the authorizing public paths | Infer exposure without a declaration, losing the warning about accidental coupling; or default to public |
| D2: what constitutes public exposure | Include runtime declarations, client-visible interface implementations, contracts, permission types, model types, published laws and C interfaces | Runtime signatures alone miss the proof API and ABI |
| D3: private implementation metadata | Keep private storage, hidden proof bodies and specialized bodies out of the semantic surface; retain their separate compiler dependencies | Treat all metadata dependencies as public, defeating useful abstraction |
| D4: source names | Spelling an external package path requires a direct dependency; public closure is metadata, not automatic imports | Make transitive names implicitly available, coupling lookup to another package's manifest |
| D5: type identity and resolver policy | Preserve resolved identities; defer version/feature unification policy | Combine visibility with an undesigned resolver |

The recommendations are precise enough to accept together. No compiler or
model implementation is authorized by this proposed status. A different
choice requires revising the RFC, rule text and paired examples before
acceptance.

## Separate dependencies

The complete manifest syntax and signature serialization remain in
[undesigned-areas](undesigned-areas.md). The RFC uses local TOML notation
to describe fixture graphs, without deciding that whole format. A graph
checker can be built after acceptance; CLI integration waits on those
format/identity decisions. Compilation performance remains a measured
implementation question, not a promised speedup from the public flag.

## Log

### 2026-12-01, RFC 0001

Raised at the owner's request after discussing dependency visibility and
incremental checking. The proposal is stacked on the RFC machinery PR.
All multi-package examples are paper cases; structural checks do not run
the dependency checker.
