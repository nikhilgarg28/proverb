# Approve the trusted dependencies of each package

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner request for version-scoped direct approvals
- **Rules:** `trust.base`, `trust.import.contract`, `mod.std.trusted`

Each selected external dependency entry needs an explicit `trusted` SemVer
requirement if its crate contains a trusted function declaration or reaches
another crate that contains one. Match the requirement against the resolved
package version. A versionless package with a trusted dependency closure must
declare a version before consumers can approve it. Approval applies to the
declaring package's edge, including an inherited dependency entry. A reusable
workspace definition cannot supply approval to its members.

For an application that depends on `sensors`, which depends on `board_hal`,
both boundaries need approval. A satisfied requirement on either boundary
does not replace the other one. Record a source declaration and the path that
reaches it in the diagnostic. An implicit own-library edge carries the
dependency path within a package without a separate approval.

Check active declarations after cfg and features select the build inputs and
before using any cached frontend result. The compiler-supplied standard
library is part of the existing trusted base. Approval is read from the
consuming manifest, including in locked and offline builds.

The approval check adds no trusted operation. An unreferenced C import is
inventoried in the selected source without needing a Core runtime binding.
Referencing it still requires the separate checked C import and backend
support.

## Log

### 2026-12-05, owner approves version-scoped edges

The owner requested an approval on each direct dependency entry whose
selected crate introduces or transitively reaches trusted assumptions.
