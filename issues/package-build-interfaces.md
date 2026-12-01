# Workspace, toolchain, and native-build interfaces

- **Kind:** decision
- **Status:** open
- **Blocks:** complete workspace CLI, toolchain pinning, and native dependency configuration
- **Rules:** `pkg.root`, `pkg.workspace`, `pkg.override`, `pkg.dev-dependencies`, `pkg.toolchain`, `pkg.native`, `pkg.scripts`

## Question

How should the manifest and CLI express the remaining accepted build
concepts without introducing ancestor search or executable manifests?

| Decision | Options | Recommendation |
|---|---|---|
| Workspace root | Root may also describe a package; virtual roots only | Permit both |
| Member invocation root | Independent member lock; explicit workspace pointer; refuse standalone member builds | Explicit member-to-root pointer, validated against the root's member list, with no ancestor search |
| Member selection | Explicit root and package flag; all members; automatic ancestor discovery | Explicit root/member selection; preserve the accepted prohibition on ancestor discovery |
| Manifest inside another source root | Silently start a separate package; reject at the nested manifest | Reject, keeping packages beside one another rather than silently pruning modules |
| Executable as dependency | May supply modules; rejected as a dependency | Permit module use without synthesizing or invoking its launcher; confirm the package-kind semantics first |
| Toolchain pin | Dedicated root file; root manifest table | Dedicated root configuration, separate from package compiler minima |
| Native inputs | Explicit header/library paths and names; discovery hooks | Declarative requirements with explicit root configuration |
| Generators | Explicit root command; automatic dependency scripts | Explicit root command only, as required by `pkg.scripts` |
| Test/development graph | Explicit contexts/targets; every root command enables dev dependencies | Explicit development contexts; ordinary library bodies retain their ordinary import graph |

Specify member/default selection, manifest field names, path-based overrides,
generator input/output declaration, and which configuration is portable
package metadata versus machine-specific root configuration. Several
executables use separate packages initially; a target/product hierarchy is
not implied. Explicit toolchain selection must not silently install or switch
toolchains while reading a dependency's manifest.

The member-root question must be decided before workspace builds are
implemented: running from a member otherwise silently uses another lock.
An explicit pointer is not an ancestor search, but its spelling, membership
validation, cycle handling, and behavior after vendoring or publishing must
be specified. A nested manifest must likewise have a deliberate diagnostic
or module-boundary meaning, rather than removing modules by accident.

The testing design must decide whether the development graph can contain
the usual test-helper dependency back to the package being tested. Ordinary
package cycles remain forbidden by `mod.cycles`; an undefined development
context must not silently create an exception. Workspace virtual roots and
roots that are themselves packages also need concrete manifest fixtures.

## Log

### 2026-12-01, package-management specification

Recorded interface details that the discussion left open. Current CLI aliases,
profiles, backend/artifact separation, and default `.` remain the baseline.

### 2026-12-01, PR #36 review

Added explicit decisions for member-local builds, manifests nested under a
source root, and depending on executable packages. Recorded the development
helper-cycle question and the need for concrete root-plus-package fixtures.
