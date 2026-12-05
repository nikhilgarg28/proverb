# Feature requests for several selected workspace packages

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision on PR #72

## Question

RFC 0006 specifies that root feature flags apply to the selected packages.
It defines validation for one root and does not define how an unqualified
feature name is distributed among several roots. It also leaves the syntax
for qualifying a root feature unspecified. [RFC 0006](https://github.com/nikhilgarg28/proverb/pull/57)

Suppose packages `a` and `b` both declare `trace`, and only `a` declares
`fast`. A local Cargo probe gave these results with both packages selected.

| Request | Cargo result |
| --- | --- |
| `--features fast` | Enables `a`'s `fast` |
| `--features trace` | Enables both packages' `trace` |
| `--features a/trace` | Enables `a`'s `trace` |
| `--features absent` | Fails because no selected package declares it |

Adopt this behavior for Proverb. Qualify with a selected package's manifest
name. Keep dependency forwarding in the manifest, where `alias/feature`
uses the consuming package's dependency key. An unqualified request must
match at least one selected package. An alternative is to require
qualification when more than one package is selected, which makes the
scope of each flag explicit and changes the Cargo command-line convention.

Workspace membership, package selection without explicit feature flags,
and metadata closure are independent of this choice.

## Log

### 2026-12-04, PR #72

The local metadata closure exposed the distinction between validating every
root's feature declarations and applying command-line requests to the crates
selected for a build. Recorded the Cargo behavior before implementing the
multi-package feature flags.

### 2026-12-04, owner decision

The owner chose the Cargo behavior. A bare name applies to all selected
packages that declare it. A qualified name applies to the named selected
package. A request with no matching declaration fails.
