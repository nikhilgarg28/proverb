# Release requirements and update scopes

- **Kind:** decision
- **Status:** open
- **Blocks:** general version-range resolution and precise update CLI behavior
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
| Git release ranges | Version field selects tags as well as registry releases; exact Git selectors only | Exact Git selectors first, then one specified tag-to-version convention |
| Targeted update | Freeze all unrelated selections; allow necessary graph adjustments | Preserve unrelated selections unless a reported constraint change requires them to move |
| Conflicting selections | Several instances; error with dependency chains | Keep the accepted initial error policy; multiple instances require a separate nominal/coherence design |

Specify deterministic tie-breaking, Git tag/branch/revision interaction,
manifest-version agreement with release metadata, and which cached candidate
information is sufficient for offline resolution. An explicit revision must
not be treated as an implicit request for a compatible but different commit.
There is no automatic proof that a publisher's compatibility claim is true.

## Log

### 2026-12-01, package-management specification

Separated the accepted selection policy from version and update details not
chosen in the package-management discussion.
