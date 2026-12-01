# Release requirements and update scopes

- **Kind:** decision
- **Status:** open
- **Blocks:** reusable Git library resolution, general version ranges, and precise update CLI behavior
- **Rules:** `pkg.git`, `pkg.resolve`, `pkg.resolve.preference`, `pkg.version`, `pkg.yank`

## Question

Which version grammar and update scope accompany the accepted one-instance
resolver? Exact versions and stable-major caret ranges are specified; the
following cases are not.

| Decision | Options | Recommendation |
|---|---|---|
| Zero-major caret ranges | Next minor/patch boundary; next major boundary | Narrow to the first nonzero compatibility component |
| Prereleases | Opt in explicitly; include automatically in stable ranges | Explicit opt-in |
| Additional requirements | Exact/caret only; inequalities, unions, wildcards | Exact/caret first |
| Git release ranges | Explicit version ranges mapped to Git release tags; reinterpret tag selectors as compatible ranges; exact selectors only | Specify explicit ranges and the tag-to-version convention before reusable Git-library distribution; keep `tag` and `rev` exact |
| Targeted update | Freeze all unrelated selections; allow necessary graph adjustments | Preserve unrelated selections unless a reported constraint change requires them to move |
| Conflicting selections | Several instances; error with dependency chains | Keep the accepted initial error policy; multiple instances require a separate nominal/coherence design |
| Local/remote identity collision | A path edge implicitly overrides remote requirements; conflict unless root explicitly overrides | Require an explicit graph-wide root override; a direct path edge alone is not an override |
| Cross-identity substitution | Retain requested nominal identity; adopt replacement identity and unify; forbid until graph-rewrite semantics exist | Defer cross-identity substitution; allow same-identity source forks and explicit dependency migrations |

Specify deterministic tie-breaking, Git tag/branch/revision interaction,
manifest-version agreement with release metadata, and which cached candidate
information is sufficient for offline resolution. An explicit revision must
not be treated as an implicit request for a compatible but different commit.
There is no automatic proof that a publisher's compatibility claim is true.

## Git diamonds and selection policy

If two libraries select different commits of `acme.dev/common` through
different exact tags, the initial one-instance policy rejects their diamond.
Diamonds whose edges resolve to the same instance remain valid. Keeping only
exact selectors for the entire Git-only period would require coordinated
pins or root overrides for ordinary reusable libraries.

The recommendation is to support an explicit version requirement, such as
`version = "^1.2.0"`, through Git release-tag discovery before that period is
treated as a usable library ecosystem. `tag = "v1.2.0"` and an explicit
revision must retain their exact meaning. Tag naming, manifest-version
agreement, and the full range grammar require an owner decision; their
implementation should not wait for a central registry.

Minimum-version selection is a distinct alternative to the accepted
newer-compatible preference. It works naturally with lower-bound-only
requirements, but needs a decision about exact pins, upper bounds, and major
versions before it can replace that policy. It does not remove the need to
authenticate and lock source bytes. A change to the accepted preference
requires the owner's decision, not just a different resolver implementation.

## Local sources and substitutions

For an app with `common = { path = "../common" }`, where common declares
identity `acme.dev/common`, and another dependency requires that identity
by a remote tag, state whether the local edge is a conflict or implicitly
overrides that remote source. Under the recommended explicit-override
policy, the unchanged graph is rejected; adding the root override admits
one local instance after rechecking all requirements under the override.

If an override instead declares `me.dev/common`, recording both names does
not settle whether the replacement's nominal types are `acme.dev/common`
or `me.dev/common`. Also specify what happens when the genuine
`me.dev/common` is independently required. The recommendation is to defer
this operation, preserving same-identity source replacement and ordinary
explicit migrations. An exception in identity matching must not become an
unimplemented equivalence rule.

## Compatibility reporting

A signature diff can report changed declarations, classes, models, enum
variants, and contracts. It cannot generally decide logical equivalence.
Decide whether publication requires that report, whether a separate command
provides it, and how unproved compatibility is represented. The current
compatibility scenarios classify promises; they are not claims that a
publication validator or proof of semantic compatibility exists. Interface
changes must be considered from both caller and implementer sides.

## Log

### 2026-12-01, package-management specification

Separated the accepted selection policy from version and update details not
chosen in the package-management discussion.

### 2026-12-01, PR #36 review

Documented the practical exact-tag diamond limitation, proposed moving
explicit Git release ranges earlier without changing exact-tag semantics,
and added the minimum-selection alternative. Recorded local/remote source
conflicts and cross-identity nominal substitution as decisions. Added the
scope and limits of a future signature-diff compatibility report.
