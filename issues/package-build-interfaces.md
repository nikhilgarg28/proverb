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
| Member selection | Explicit root and package flag; all members; automatic ancestor discovery | Explicit root/member selection; preserve the accepted prohibition on ancestor discovery |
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

## Log

### 2026-12-01, package-management specification

Recorded interface details that the discussion left open. Current CLI aliases,
profiles, backend/artifact separation, and default `.` remain the baseline.
