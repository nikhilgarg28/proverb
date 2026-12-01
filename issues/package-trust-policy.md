# Root admission of dependencies with trusted C imports

- **Kind:** decision
- **Status:** open
- **Blocks:** admission policy for fetched packages containing trusted foreign declarations
- **Rules:** `pkg.check`, `trust.import.contract`, `trust.import.all-trusted`

## Question

Should the root have to opt in to each dependency package that contributes
trusted C imports, or is a complete trust inventory and update report enough?

The existing trust model already requires listing imported contracts in a
build report. Package management must aggregate those declarations across
the graph with canonical identities, selected versions/revisions, source
locations, contracts, frame assumptions, and written reasons. Dependency
updates must expose added, removed, and changed assumptions. Ordinary proof
checking does not establish that the foreign implementations keep them.

| Policy | Benefit | Cost |
|---|---|---|
| Reports only | Existing source rules, with visible graph-wide assumptions | A new binding dependency can be built without explicit root opt-in |
| Root per-package opt-in plus reports | Intentional admission of packages that assume foreign behavior | More root configuration; an admitted package can still change its assumptions on update |
| Root approval of exact declaration sets | New or changed assumptions require renewed approval | A contract-inventory identity and update workflow need a further design |

Recommend per-package opt-in plus complete reports initially. An allow-list
must use resolved canonical identities rather than short import aliases;
dependency manifests cannot grant approval to themselves. It does not prove
the native code correct and must not conceal changes within an already
admitted package. The precise policy for the root package's own imports and
approval configuration belongs in the eventual record.

The standard library's privileges attach to the selected `std` instance.
`--std <dir>` is an explicit root command-line choice, never something a
dependency manifest may arrange.

## Log

### 2026-12-01, PR #36 review

The review correctly distinguished adding no new kinds of trust from adding
more concrete trusted C assumptions through dependencies. Graph-wide
reporting has been clarified; the owner was asked to choose whether root
per-package opt-in is also required.
