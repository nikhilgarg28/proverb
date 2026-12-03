# Public and private crate dependencies

- **Kind:** decision
- **Status:** open
- **Blocks:** package exposure checking; consolidated RFC 0006
- **Rules:** `mod.dependency.visibility`, `mod.dependency.exposure`, `mod.dependency.logical`, `mod.dependency.representation`, `mod.dependency.import`, `mod.dependency.identity`

## Question

Should Proverb adopt [RFC 0006](../design/rfcs/0006-code-organization.md)
and its proposed rules and package examples?

| Decision | Recommendation | Alternative and cost |
|---|---|---|
| D1: private default and transitive public closure | A Boolean public attribute, false by default; compare actual exposure with the authorizing public paths | Infer exposure without a declaration, losing the warning about accidental coupling; or default to public |
| D2: what constitutes public exposure | Include runtime declarations, client-visible interface implementations, contracts, permission types, model types, published laws and C interfaces | Runtime signatures alone miss the proof API and ABI |
| D3: private implementation metadata | Keep private storage, hidden proof bodies and specialized bodies out of the semantic surface; retain their separate compiler dependencies | Treat all metadata dependencies as public, defeating useful abstraction |
| D4: source names | A direct crate alias permits its public and re-exported paths; public closure does not insert transitive aliases | Make transitive names implicitly available, coupling lookup to another package's manifest |
| D5: type identity and resolver policy | Preserve resolved crate identities; use RFC 0006's one-instance/cfg policy | Combine visibility with an undesigned resolver |

The recommendations are precise enough to accept together. No compiler or
model implementation is authorized by this proposed status. A different
choice requires revising the RFC, rule text and paired examples before
acceptance.

## Consolidation

The current proposal is in RFC 0006, including the manifest schema, re-exports
and module-level proof opacity. Exposure belongs to resolved crate edges, not
all crates in one package. The table above is retained as the original decision
list; identity/coherence follow the consolidated one-instance resolver.

## Implementation boundary

RFC 0006 now specifies semantic manifests and crate edge selection. Its separate
package-formats issue retains discovery/lock encoding prerequisites. A graph
reference checker and package fixtures must precede the fast implementation;
no measured compilation speedup follows from the public flag alone.

## Log

### 2026-12-01, RFC 0001

Raised at the owner's request after discussing dependency visibility and
incremental checking. The proposal is stacked on the RFC machinery PR.
All multi-package examples are paper cases; structural checks do not run
the dependency checker.

### 2026-12-02, owner consolidation request

Folded the proposed RFC 0001 into RFC 0006 at the owner's request. Rule IDs
and boundary intent are retained, with crate edges and public re-exports.
This closes no semantic decision and does not mark either proposal accepted.
