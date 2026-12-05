# RFC 0006: Code organization, packages, configuration and tests

- **Status:** accepted
- **Issue:** issues/code-organization.md
- **Supersedes:** none

## Summary

Use explicit modules, descendant privacy and distinct package/crate identities.
Add registry-free packages, crate-specific public/private dependencies, structural cfg, and ordinary tests with a return-value protocol and isolated
processes. Keep the incremental edit/run workflow fine-grained.
A module remains separately compilable; items remain independently checked
and cached inside it. File layout does not make a crate a body-compilation unit.

The Rust/Cargo policy audit is complete; its individual decisions and preserved
agreements are recorded in [the audit issue](../../issues/code-organization-audit.md).
The owner accepted the revised RFC for implementation. The remaining protocol
and platform prerequisites are tracked separately.

The owner requested this direction. This RFC makes the exact rules reviewable;
it is not an implementation or a claim that the examples compile. It revises
the directory-module/file-private choices in chapter 16 and name-binding,
crate ownership for implementations, and logical module identities used by the explicit-opening policy in RFC 0008.
Existing decided fixtures remain unchanged until an explicitly authorized
migration reconciles them. The staged rules describe the proposed replacement.

The agreed Scope::Needs extension is included below for one-record traceability.
Its normative patch and boundary examples are a separate stacked PR, without
a second RFC. It does not make the whole testing proposal accepted, and the
module/testing proposal can be reviewed without merging that scope patch.


This record consolidates the package/manifest design from
[PR #36](https://github.com/nikhilgarg28/proverb/pull/36) and the proposed public/private
dependency design from [RFC 0001 / PR #43](https://github.com/nikhilgarg28/proverb/pull/43).
The original branch records and review history are preserved there. RFC 0001
was never accepted; this is a consolidation of proposals, not a claim of formal
supersession of an accepted numbered RFC. Its six rule identifiers are retained,
with crate-based edges, module opacity and re-exports replacing its old assumptions.
The earlier package record's authority-based identity and lock policies are
retained; its one-crate package and directory-module organization are replaced
by the owner's newer direction.

## Motivation

A small unit test should live beside its implementation without exporting
internals, repeating cfg on every helper, inventing a testing-only assertion
language or rebuilding an entire crate after editing one test:

```proverb
fn answer() -> u32 { 42u32 }

#[cfg(test)]
mod tests {
    use std::test::{TestResult, expect_eq};

    #[test]
    fn answer_is_42() -> TestResult {
        expect_eq(&super::answer(), &42u32, "answer changed")?;
        Ok(())
    }
}
```

Moving the child module to `tests.prvb` and replacing its body with `mod tests;`
must preserve its identity and access. A different sibling module does not
gain private access merely because it appears in the same file. Production
compilation excludes the whole tests module before name/type/proof checking.

These are proposed source forms. The examples are paper programs, not evidence
of parser, resolver, proof, runtime or performance support.

## Design

### Package, crate, module and file

A package is the manifest/version/distribution unit. A crate is one library,
executable or integration-test root and its explicit module tree. A module is
a namespace with declarations and a compilation signature. A file is storage
for one out-of-line module or a tree of inline modules. They are not synonyms.

```text
Proverb.toml
src/
  lib.prvb                  library crate root
  main.prvb                 default executable crate root
  parser.prvb               loaded by mod parser; in lib.prvb
  parser/
    tests.prvb              loaded by mod tests; in parser.prvb
  net/
    mod.prvb                alternative directory-module form
    client.prvb             loaded by mod client; in net/mod.prvb
  bin/
    inspect.prvb            additional executable crate root
    migrate/main.prvb       alternative root for another executable
tests/
  public_api.prvb           integration-test crate root
```

`lib.prvb` and `main.prvb` are the conventional roots; `bin/` contains additional
executables. There is no special `bin.prvb` root. An explicit manifest path can
use that spelling if desired. Both `foo.prvb` and `foo/mod.prvb` are supported;
if both exist for an active `mod foo;`, report ambiguity. An inline module's
out-of-line children are resolved under its logical name as specified in
`mod.no-declaration`. Avoid implicit recursive directory scanning and path
attributes in the first version. Undeclared files contribute nothing.

A package with both lib and main has two crates. `crate::parser` in the binary
means the binary's parser, not the library's. The binary imports its library by
its dependency name. `pub(crate)` never crosses that boundary. An integration
crate likewise sees only the normal library's published API.

`mod`, `crate`, `self`, `super`, the visibility forms and their syntax are fixed
by this proposal. Item definitions and use bindings share the module's relevant
namespace. Descendants use parent names through `super`/`crate` or an explicit
import; access permission does not inject unqualified names.

A `#[path = "file.prvb"] mod name;` selects a source file explicitly. Inline
modules can use a directory path attribute to locate their children. Resolution
uses the containing source file/inline context as specified in mod.path, matching
Rust's distinction between file-scope and inline declarations. The logical name
remains name; cfg can remove the entire declaration before loading. Missing paths
fail without fallback, and package boundaries/symlink checks remain in force.

### Privacy, re-exports and contracts

Unmarked items, fields and ordinary methods are visible in the declaring module
and descendants. `pub(self)` is explicit default privacy; `pub(super)` and
`pub(in crate::ancestor)` widen to an ancestor subtree (restricted paths may
also start with `self` or `super`); `pub(crate)` reaches the
crate; `pub` permits external use through accessible paths. Parent access to a
child's private fields is not implied. Fields may be declared `pub` inside a private or crate-visible struct; access
and signature exposure use the intersection with the container’s visibility.
This is module privacy, not file privacy.

Explicit re-exports are proposed so a public API need not expose its file layout:

```proverb
mod detail { pub struct Parser {} }
pub use crate::detail::Parser;
```

The item is public while its defining module is private. The alias exposes one
identity, not a duplicate type. It cannot widen a private item's own visibility,
re-export an inaccessible field or create a second impl identity. Every path
segment must be accessible unless an accessible re-export supplies another path.
Nested use trees, `{self, Item}`, per-item aliases, `as _` trait imports and
block-local imports follow Rust’s forms. A brace-list `self` imports only the
prefix’s type-namespace binding. Glob imports and re-exports follow mod.use.glob:
named bindings win, duplicate paths to one identity deduplicate, and distinct
candidates are ambiguous when used. Public globs preserve the visibility of each
imported binding instead of widening private contents. Declaration indexes retain
these candidates and dependencies; function bodies are not needed for lookup.
Declared visibility is an upper
bound; signatures/contracts must use dependencies reachable throughout the API's
effective audience. A dependency can be reachable by a public re-export even
when its defining path is private. Signature serialization records identities
and usable public paths, not a hardcoded inaccessible spelling.

A public type in a private module can also become externally usable through a
public signature, while its module path stays inaccessible. Callers may infer that
type and use its public API. Its public fields/methods and associated results join
the semantic exposure closure. A truly private type or predicate is not made
public by mentioning it in a signature; that remains an error. This is caller-side
inference over declared signatures, not inference of exported contracts from bodies.

Runtime function bodies are opaque to callers. Logical calls also remain opaque;
RFC 0008, now on main, supplies explicit `unfold!` and its separate authority rules.
Free logical functions permit explicit opening in their module and descendants;
implementation members additionally require a matching receiver context. This
RFC supplies logical module identities, not a competing proof-opening policy.
Proofs using an explicit opening record its body dependency. Publishing a lemma
exposes its contract, not its proof body.

### Implementation placement and coherence

Moving impls to a child module must not become illegal merely because types and
traits are organized in different files. An inherent impl stays in the owning
crate. P12 adopts the ordered local-type test for trait impls: owning the trait
suffices; otherwise inspect the receiver and then trait type arguments, require a
local nominal type, and forbid uncovered generic parameters before the first one.
Thus the crate defining Local may implement foreign::Convert<Local> for
foreign::Packet. A foreign constructor around Local is not local; an alias does
not manufacture ownership. Ordinary constructors cover parameters, so
Convert<Local> for foreign::Holder<T> can pass ownership while Convert<T, Local>
for foreign::Packet fails if T is uncovered before Local. All other trait/impl
validity and law requirements still apply. Library wrappers have no implicit
fundamental-type privilege; value/logical arguments, bounds and associated item
bodies do not supply ownership. Private fields still require normal access, and
sharing a package does not merge crate ownership.

This retains O5's move from module to crate ownership and refines trait ownership
under P12. It requires a declaration-only impl index over receiver and ordinary
trait-argument patterns. The accepted RFC 0007 overlap rule ignores logical indices;
bounds, associated outputs and logical inequality proofs cannot separate overlapping
heads. Candidate application still checks bounds and logical constraints. Associated
type/constant definitions cannot distinguish
implementations or evade overlap; gen.assoc still excludes them from selection.
Across the selected build graph duplicate/overlapping impls remain errors;
source order does not choose a winner. Blanket impl and specialization policies
are unchanged. Lookup caches depend on relevant index buckets, including absence.

Trait methods require the trait itself in scope, whether its implementation is
local or external. A declaration, named/anonymous import, prelude entry or
applicable generic bound can supply it; importing the declaring module alone
cannot. Distinct traits may have same-named methods on one type. Ambiguity is
reported at a call, where `Trait::method(&receiver, ...)` can select an
`&self` method from the intended trait. In both short and long qualified
forms, the first argument uses the receiver’s ordinary call-site mode.
Dot-call receivers retain their existing mode rules. At the same applicable
receiver candidate, accessible inherent methods take
precedence. Duplicate inherent methods remain illegal. This aligns lookup with
Rust without adopting Rust’s reference coercions or changing Proverb’s receiver
permissions. The covered-local-type orphan rule above records the P12 decision.

### Packages, manifests and registry-free distribution

One package has at most one library, plus binary and test crates. A repository
can contain any number of packages with separate manifests, identities and
versions. A workspace coordinates selected members and a root lockfile without
adding dependencies or private access. Fetching a repository does not select
all its members for checking or compilation.

```text
github.com/acme/toolkit
  Proverb.toml                 optional workspace root
  codec/Proverb.toml           package github.com/acme/toolkit/codec
  codec/src/lib.prvb
  codec/src/bin/inspect.prvb
  transport/Proverb.toml       independently versioned package
  transport/src/lib.prvb
```

The canonical manifest and lock filenames are `Proverb.toml` and `Proverb.lock`,
retaining the earlier package proposal's casing. The lowercase illustrative
fixtures introduced by this RFC are migrated in this revision; other RFCs'
historical fixtures are not silently rewritten. There is no case-insensitive
fallback. P08 adopts ancestor discovery for package commands. Without an explicit
--manifest-path, start at the current directory (or a selected package directory)
and find the nearest Proverb.toml. Stop there: an unreadable or invalid nearer
manifest is an error, not permission to skip to an outer project. An explicit
manifest path is relative to the invocation directory and selects exactly that
file; errors do not trigger fallback. No manifest found is an error. Existing
loose-source/core modes remain explicit and do not discover packages or fetch
imports from source names.

Manifest-editing package commands use the same discovery. From codec/src, an add
operation edits the discovered codec/Proverb.toml. At a virtual workspace root,
a package-specific edit without a selected package requires a member selection;
it does not silently choose a member or an outer package. Workspace defaults select build packages under pkg.workspace.selection; they do
not supply an implicit edit destination at a virtual root.

The semantic table inventory is below. Feature defaults and local groups are
settled in P03a; build-context boundaries follow P03b and platform tables P04a.
Optional dependencies and forwarding follow P05; additive crate dependencies follow P06a.
Unknown/unused keys warn, while malformed known fields and recognized unsupported
behavioral options fail. package.metadata/workspace.metadata are uninterpreted user
tables. The retired local-crate/catalogue forms and unsupported build hooks still
fail explicitly. A manifest is data, never a build script.
Wire encodings for discovery, locks and source digests remain separately listed
implementation prerequisites; this table does not claim those protocols exist.

| Table | Fields and defaults |
|---|---|
| Root | Optional `manifest-version = 1`; omitted means 1. Unsupported versions fail. Unused keys warn and have no effect. |
| package | Required package `name` (hyphens allowed); optional Boolean `autolib`, `autobins`, `autotests` (default true); optional `identity`, `version`, `publish` (Boolean, default true); identity requires version. Version is full SemVer MAJOR.MINOR.PATCH, including zero-major, prerelease and build metadata under pkg.version. Local packages may omit identity/version. publish governs future publication commands, not whether Git source can be fetched; it never publishes automatically. `workspace` locates an explicit workspace root. Descriptive fields follow pkg.metadata: authors/keywords/categories lists, description/license/license-file/repository/homepage/documentation strings and readme string/Boolean. |
| dependencies | Source requirement entries keyed by local aliases (hyphens normalize to underscores): either `path`, or `package`, optional `version` and at most one of `tag`, `branch`, `rev`; a remote entry may add `git` and `subdirectory` location constraints. Version alone selects release tags; with a snapshot selector it is a version assertion. Without either, use the default branch. Revision abbreviations must be unambiguous and lock to full commits. Optional `cfg` is a list of exact declared selections; `features` is a string list of explicit dependency feature requests; Boolean `default-features` defaults to true; Boolean `optional` defaults to false and requires activation when true. Only active build edges contribute enabled-feature requests. Boolean `public` defaults to false and applies to every inherited edge. Alternatively use `workspace = true` to inherit the same-key workspace definition under pkg.workspace.inheritance. These requirements are shared by all crates, not merely a source catalogue. |
| lib, bin, test | `[lib]` declares the sole library with optional `name`; `[[bin]]`/`[[test]]` declare binaries/integration tests with required `name`. `path` may be omitted only when unambiguous from conventions. Target identity is `(kind, name)`. An explicit entry replaces the inferred target of that identity and suppresses same-kind inference from its source path; paths stay within the package. |
| lib.dependencies, bin.dependencies, test.dependencies | Each target’s subtable adds crate-local requirements with the same source-entry fields as dependencies. The own-library edge is automatic and cannot be configured with local-crate. Boolean public on external source requirements defaults to false. An empty table adds nothing and cannot suppress shared external dependencies or the automatic own-library edge. For array targets, the subtable belongs to the preceding array entry. An ordinary source requirement resolving to this package instance is also rejected as explicit own-library configuration. The old dependency="CATALOGUE_KEY" indirection is removed. |
| dev-dependencies | Same source entries as dependencies except optional=true is forbidden (false is allowed), available only in this package's test configurations; all edges private (public omitted/false only). The same key may augment a compatible normal requirement under P07; neither entry shadows the other. |
| target.<selector>.dependencies, target.<selector>.dev-dependencies | Source requirements gated by a platform predicate or exact target identifier under pkg.target-predicate/target-dependencies; same fields as the unconditional table. Feature/test/custom cfg predicates are rejected. |
| lib.target.<selector>.dependencies, bin.target.<selector>.dependencies, test.target.<selector>.dependencies | Additional ordinary source requirements gated by the same platform selectors, scoped to the owning crate. Array-target subtables belong to the preceding entry. No crate-local dev-dependency table is introduced here. |
| cfg | Exact `flags` list and `values` map; semantics under cfg.inputs. The reserved feature key cannot be declared here. |
| features | Keys declare feature names; values contain local feature names and dep:alias / alias/feature / alias?/feature entries under cfg.feature-forwarding. Optional dependencies may synthesize same-named features. `name = []` declares a leaf. The optional `default` group is automatically requested under cfg.feature-defaults. |
| workspace | `members` paths/globs and literal-directory `exclude` entries (literal members take precedence); in-tree path dependencies join automatically unless excluded; conflicting workspace ownership fails. Optional `default-members` selects root-invocation defaults; root may also contain package. Membership grants no aliases or private access. |
| workspace.package | Inheritable version/publish and descriptive fields. Members opt in per field with `field.workspace = true`; no implicit identity/name/target/cfg inheritance. |
| workspace.dependencies | Reusable source definitions, not edges. Members opt in with `alias = { workspace = true }` in any supported dependency table. Features add; a consuming default-features value overrides the definition for that entry. optional/public are omitted/false on the definition, and belong to consuming entries. Source fields on an inheriting entry are unused (warn/ignore); exact cfg cannot be restated only with the same normalized set. |
| patch."SOURCE" | Root-only candidate table keyed by the original authorized Git repository URL. Each entry label supplies `package="canonical/identity"` and `path` or a replacement `git` locator/selector. Labels are not aliases; replacement identity must match. Version constraints and lock/update rules govern selection; explicit snapshots and path inputs are not retargeted. The old `overrides` table is retired. |
| package.metadata, workspace.metadata | Uninterpreted user tables; do not affect resolution or execute code |

A manifest must contain package, workspace, or both. The default library name
is the package name with hyphens replaced by underscores; the default main
binary keeps the package name. Other binary/test names come from filenames.
A library and binary may share a name; two binaries may not. An explicit target
also suppresses inference of that kind from the same source path, so renaming
the `src/main.prvb` target does not infer a second executable from that file.
An explicit library
name changes the default alias used by its sibling binaries/tests. Source aliases
also normalize hyphens and must be valid non-reserved Proverb identifiers;
collisions are checked after normalization. An explicit valid alias/name is
required when the default would not be a source identifier. Package names are
distribution labels, not implicit source bindings.

`autolib = false`, `autobins = false` and `autotests = false` under `[package]`
disable automatic discovery of that kind; explicit targets still work. Omitted
switches are true. A lone library still needs no target table. TOML permits only
one `[lib]`; a second library is a separate package. `[package.metadata]` and
`[workspace.metadata]` carry tool-owned data; there is no root `[metadata]` table.

Here is the full form for a package with a library and CLI:

```toml
manifest-version = 1

[package]
name = "codec"
identity = "github.com/acme/toolkit/codec"
version = "1.4.0"

[dependencies]
common = { package = "acme.dev/common", version = "^1.0.0" }

[lib]
name = "codec"
path = "src/lib.prvb"
[lib.dependencies]
bytes = { package = "acme.dev/bytes", version = "^2.1.0", public = true }

[[bin]]
name = "inspect"
path = "src/bin/inspect.prvb"
[bin.dependencies]
args = { package = "github.com/acme/args", version = "^1.0.0" }
```

P06a uses additive dependency scope. Package-level requirements are shared by
all crates; each crate table adds its own direct or explicitly inherited source requirements. Here the
library directly receives common and bytes, while inspect directly receives
common, args and the automatic own-library edge codec. The latter also reaches
bytes transitively. A library-only selection never activates args. An empty
crate dependency table adds nothing and cannot remove shared requirements.
There is no replacement/subtraction mode or separate source catalogue. To keep
an external dependency out of a crate, declare it only in the crates needing it.

Shared public=true applies to each inherited edge. A crate-local public field
authorizes only that crate's edge and cannot authorize a sibling's independently
declared dependency. P06c1 rejects repeated keys between unconditional shared and
crate-local dependency tables, even when both entries are identical. There is no
field merge or override for that unconditional pair. Matching platform entries
otherwise compose as described below. Automatic library aliases remain reserved.
Reusable source definitions live in workspace.dependencies and create no edges.

For a separate package named app, to request different codec features in different
crates, move the shared entry into each crate that needs it:

```toml
[lib.dependencies]
codec = { path = "../codec", default-features = false }

[[bin]]
name = "tool"
[bin.dependencies]
codec = { path = "../codec", features = ["simd"], default-features = false }
```

There is no codec entry in the shared [dependencies] table. Repeating the key
across these two distinct local tables is valid. A library-only build requests
no codec features; a tool build also builds its own library, and both requests
combine on the same codec instance/context, enabling simd there. Per-crate
requests do not provide independently configured dependency copies.

The shared/local duplicate is a manifest error even if the local crate is not
selected or both entries are optional and disabled. Diagnostics identify both
origins and suggest this refactoring. This checks declarations without compiling
unselected source. Normalized alias collisions remain errors under the existing
rule. Distinct aliases may still name one dependency instance under the existing
alias rules; this is key uniqueness, not package-identity uniqueness. Explicit
workspace inheritance follows P10; normal/dev reuse follows P07 below.

Unit tests inherit their crate's shared and local normal requirements, plus the
package's development requirements. Integration-test crates receive shared normal
and development requirements plus their own additions, not sibling additions.
Dependencies never inherit test=true. Source cfg and absence of imports do not
remove an otherwise active declared edge. Optional activation and platform
selection still apply within the declaration's scope. Feature requests combine
under the already chosen context rules; scope does not make per-caller copies.

P06b/P06c3 supply each binary and integration-test crate with an automatic
own-library edge when the package has a library. Its alias is the library target
name, including a renamed [lib] name. Adding a dependency table, even an empty
one, cannot remove it; there is no opt-out or per-edge configuration. local-crate
entries are removed, including entries that would add another own-library alias.
Use the library name in source. A binary-only package gets no fabricated library
dependency, and the library's normal and unit-test builds get no self-edge.
A source entry resolving to this package instance is also rejected as explicit
own-library configuration: bin.dependencies own_api={path="."} cannot recreate
an extra alias. A binary-to-library edge need not form a crate cycle, so diagnose
the unsupported self entry directly. Another resolved release instance of the
same canonical package remains an ordinary external dependency.

In each selected consumer, an external declaration using the normalized library
alias is an error before body checking, even if unused or optional and disabled.
Count platform-matching declarations of directly available dependency kinds,
including shared entries. Off-platform declarations and unselected siblings do
not collide in this graph; dev declarations count only in test environments.
The library itself has no generated self-alias, so this restriction does not
reserve its name in its own dependency namespace. Existing unconditional
shared/local validation still applies. Report both the library and the external
entry and suggest renaming the external alias or library target. For example,
a codec library and an external codec requirement in tool conflict; renaming
the latter to other_codec lets tool use both. Normal/dev composition follows P07
below and cannot replace the automatic own-library edge.

The library and its active transitive dependencies are checked even if the binary
never mentions its alias. For example, a codec library with crate-local crypto
and a tool binary with crate-local args gives tool direct aliases codec and args,
while crypto is built transitively. tool cannot call crypto::hash without its own
direct edge, nor codec::secret when secret is private or pub(crate). Sharing a
package does not merge crate privacy. A public path does not create a transitive
source alias. P06c3 removes public-dependency exposure checks for pub declarations
in binary/test executables, so a pub fn in tool may return codec::Value without
additional configuration. The normal codec library's own API still requires
public paths to its exposed dependencies; the executable exemption cannot
repair an invalid library interface.

The automatic dependency is the normal library build with test unset, including
when checking a binary's unit tests or an integration-test crate. A separate
library unit-test build has its own selected declarations and cache identity.
The edge uses its package's resolved features/cfg and adds no independent default
feature request, so --no-default-features is preserved. P03b's test graph feature
unions and independent production validation still apply.

P07 permits compatible normal and development requirements to share one manifest
key. For a package named app:

```toml
[dependencies]
codec = { path = "../codec", features = ["base"], default-features = false }

[dev-dependencies]
codec = { path = "../codec", features = ["test_support"], default-features = false }
```

Normal builds request base; test builds request base and test_support from one
codec instance and expose one codec alias. Preserve both declaration origins and
kinds. Each active entry contributes its features/defaults and exact cfg requests;
neither entry overrides the other. If either requests defaults, they are enabled.
Exact cfg requests must agree. Both version requirements participate in ordinary
resolution; they must select the same instance for this direct alias. Two
incompatible release lines may coexist elsewhere but cannot both bind codec.
Report both origins and conflicting identities/configurations. Distinct aliases
can repair a binding of otherwise valid different instances; they cannot repair
conflicting exact cfg on one instance or incompatible same-line version pins.
Those requests must agree under their existing rules. Existing normalized-alias collision
rules still reject different keys normalizing to the same source name.

Composition is per selected crate after workspace inheritance, crate scope,
platform matching and optional activation. Compose each kind before composing
normal and dev requests. The unconditional shared/local duplicate ban and
automatic own-library reservation still apply. A dev entry may supply codec while an optional normal codec
entry is disabled; that does not activate the normal entry, its associated local
feature or its ordinary requests. Per-declaration forwarding is described under
P05 below. No development alias or request enters a normal production graph merely
because it shares a key; transitive test-graph feature unions still follow P03b.
Independent production validation remains mandatory in the default test command.

Public authorization on a normal library edge is preserved; the private dev edge
neither grants nor revokes it. P06c3's executable exemption does not waive checking
the normal library's API. P16 requires one canonical package/source family for a
key across entries retained in resolution, including inactive platform/root optional
entries; excluded nonmember dev/bin/test sources are not acquired for this check; P11 broadens lock resolution without adding build
aliases or development features to production. No additional crate scope follows.

Module/item compilation is unchanged. The deliberate cost is that an unrelated
binary still builds its package library; independent tools can instead occupy
separate packages in one repository/workspace. Cargo resolver reuse still needs
a crate-selection adapter, whose complete integration has not been demonstrated.

P04a adds platform-specific normal and development requirements:

```toml
[target.'cfg(windows)'.dependencies]
win_api = { path = "../win-api" }

[target.'cfg(unix)'.dependencies]
posix = { path = "../posix" }

[target.x86_64-unknown-linux-gnu.dev-dependencies]
linux_test_helper = { path = "../linux-test-helper" }
```

The predicate uses all/any/not and the source cfg grammar, restricted to unix,
windows and the listed target_* facts from explicit target/toolchain inputs.
It cannot read arbitrary user cfg, features, test, debug_assertions, proc_macro
or panic. Invalid predicates are errors even in inactive tables. Exact identifiers
match exactly. Cross-compilation uses the consuming crate's target facts; these
are not facts about the machine running the command.

Platform selection combines with declaration scope. Matching package-level
requirements become shared edges in every selected crate. Crate-local platform
requirements, for example [lib.target.'cfg(unix)'.dependencies], add edges only in
that crate. A false predicate supplies no build alias or feature/default request;
its requirement still participates in P04b resolution. An empty [lib.dependencies]
cannot suppress either shared platform requirements or independent lib.target
additions. Dev requirements additionally need the package's tests to be selected.
Eligible tables add requirements; they never replace unconditional declarations.
Source cfg alone does not remove an otherwise active manifest edge.

Matching platform declarations compose as in Cargo. An unconditional codec entry
can request base features while a matching Unix entry adds unix_support:

```toml
[dependencies]
codec = { path = "../codec", features = ["base"] }

[target.'cfg(unix)'.dependencies]
codec = { path = "../codec", features = ["unix_support"] }
```

Active requests supply one alias for one resolved instance. Features union,
defaults apply if any active declaration requests them, and exact cfg must
agree. An active public normal declaration supplies public authorization.
Identical requests are idempotent. Neither exact selector nor table order gives
precedence. Disabled optional and unmatched declarations contribute no build
requests. P16 still requires one source family across retained declarations.

P04b adopts across-platform version resolution: platform-inactive requirements still constrain selected
versions and belong in the lock. P11 also covers every workspace member
and all root crate/development/optional/feature requirements. Excluding compilation does not promise that no metadata acquisition is
needed. Declared build tasks follow the execution boundary below; their concrete
protocol remains a package-formats prerequisite.

For example, app requires common ^1 unconditionally and windows_helper only
under cfg(windows). If windows_helper requires common =1.4.0, resolution must
choose common 1.4.0 even on Linux, although common 1.8.0 would satisfy app alone.
If app instead pins =1.8.0, resolution fails on Linux too: the two exact pins
conflict within one compatibility line. Diagnostics include the off-platform
requirement chain rather than claiming a conflict in compiled Linux code.

There are two graphs. P11 seeds resolution from every workspace member (or all
crates of a standalone root), including development, optional and platform
requirements and all root feature groups. It expands the resulting transitive
requirements without platform filtering, even under a never-true cfg(any()).
For reached nonmember packages it follows the library and the feature requests
reaching that library, not their sibling binaries/tests, own dev dependencies or
entire workspaces. Unused workspace definitions are not edges. Missing metadata or
incompatible release pins from an unselected root member can fail resolution.
This is the deliberate cost of a common lock, not compilation of those members.

The build graph is the selected-platform projection. Only its active edges add
aliases, enabled features and exact cfg requests; only its selected source is
type-checked and proved. A Windows-only request for a feature named legacy can
require a candidate to declare legacy without enabling it in a Linux build.
Similarly, an inactive exact cfg request cannot cause a Linux cfg conflict.
Resolving a package's metadata is not checking its source or proofs. Nor are all
retained requirements counted as simultaneously matching build declarations. For
example, complementary platform entries using the same alias with =1.4.0 and ^1
requirements resolve together to 1.4.0, while only one supplies the selected build
entry. Replacing ^1 with =1.8.0 fails version resolution even though there is no
platform overlap.

The lock covers the resolution closure as well as the build graph. Changing an
off-platform local manifest can therefore invalidate --locked on Linux. Offline
resolution fails if required metadata is unavailable locally; it must not silently
drop the requirement. An implementation may need to acquire inactive packages'
metadata, but this rule does not mandate eagerly fetching every inactive body.
A complete lock permits derivation of another existing platform/feature/member
context without adding records or rewriting the lock. It still cannot guarantee
toolchain support, source availability, successful typing/proofs or compatible exact
cfg in that selected graph. Exact wire encoding remains separate work.

For a simple library, a shared requirement needs no crate-local repetition:

```toml
manifest-version = 1
[package]
name = "client"
version = "1.0.0"
[dependencies]
codec = { package = "github.com/acme/toolkit/codec", version = "^1.4.0" }
```

External edges always select a package's one library, so no external crate
selector is necessary. A binary-only package is not a source library dependency;
tool installation/invocation is separate future tooling. A package with two
libraries must split them into two packages, optionally in one workspace/repo.

### Identity, Git selection and fetching

| Identity component | Example | Role |
|---|---|---|
| Canonical package | github.com/acme/toolkit/codec | Naming authority plus package path |
| Selected instance | Release 1.4.2 at a full Git commit | Root resolution |
| Defining crate | target kind and name | Nominal identity, coherence and visibility |
| Consumer alias | wire | Source import root; does not rename definitions |
| Source locator | repository URL + codec directory | Acquisition, not nominal identity |
| Source digest | Algorithm-tagged digest of selected bytes | Integrity and cache input, not a type identity |

GitHub maps exactly owner/repository to a Git repository and the remaining path
to a package directory. No repository-boundary probing is allowed. Thus
github.com/acme/toolkit/codec selects codec/Proverb.toml in acme/toolkit.
Independent identities such as acme.dev/codec can authorize a repository and
subdirectory through static HTTPS discovery. Both mapping and manifest identity
must agree; a repository cannot claim someone else's authority by self-declaration.
Explicit URLs do not bypass that check. Credentials remain outside committed
metadata, and private authentication failures never fall back to public names.

The initial transport fetches the repository tree at the required commit into
a shared Git cache; it need not fetch all history. Multiple packages at one
revision share source storage. Different packages may select different revisions
of the same repository and keep separate immutable snapshots. Sharing a repo
does not unify versions. P11 determines the workspace-wide resolution closure,
including off-platform requirements; crate/platform/feature selection determines
compilation. An invalid unrelated package manifest in a fetched tree
is not a resolution or build input merely because that tree was fetched.

A path dependency within a fetched repo is deliberately different: ../common
means common in that same commit, not an arbitrary checkout on the user's machine
and not an independently selected release. It imposes that exact sibling snapshot.
To independently version common, use its canonical identity and a version range.
All fetched sibling packages must declare their distributed identities. A path
escaping the fetched tree is rejected. Local development paths may use siblings;
module loading may never cross package boundaries even when the files are nearby.

Version ranges work directly over Git release tags. A repository-root package
uses v1.4.2; a nested codec package uses codec/v1.4.2 (or the full nested path).
The tagged manifest must have the requested identity and matching version.
A branch/tag/rev may carry an optional version assertion, checked against its
selected manifest; failure never searches for another release. With neither a
version nor a selector, use the authorized repository's default branch. A version
alone still searches release tags even with an explicit git URL. Thus Proverb
retains registry-free SemVer selection; Cargo's Git version field only asserts.
Abbreviated revisions must resolve unambiguously and lock to full commit IDs.
Moving branch/tag/default-branch references do not change a satisfying lock. The owner chose Cargo-compatible version requirements in P02:
bare versions mean caret, including zero-major releases; exact, tilde, wildcard
and comparison requirements are available. Commas mean intersection, not union.
Malformed requirements fail before acquisition; valid but unsatisfied ranges
report resolution errors. Registry publication restrictions (such as banning
bare `*`) are not part of requirement matching and remain future policy.

For example, `1.4.2` means >=1.4.2 and <2.0.0, `0.4.2` means >=0.4.2 and <0.5.0,
and `0.0.3` means >=0.0.3 and <0.0.4. `=1.4.2` pins that version; `~1.4.2`
permits patch updates below 1.5.0. Partial requirements such as `1`, `1.4`,
`~1`, `=1.4`, and wildcard suffixes retain Cargo's meaning. The complete
operator predicates, stable-version expansions and prerelease eligibility rule
are in pkg.version. Partial comparators retain their own suffix tests: even
with another comparator opting into 1.4.0-beta.2, ^1 can match it while ~1, =1
and 1.* do not. This is specified directly rather than inferred from the stable
range table. The adopted parser boundaries use ASCII spaces, full triples before
prerelease/build suffixes, u64 numeric components and at most 32 comparators.
A bare wildcard stands alone; numeric-prefix wildcards follow their operator.

Prereleases need explicit opt-in for their exact major/minor/patch triple.
A bare `1.4.0-beta.1` can match later 1.4.0 prereleases and compatible stable
releases, but does not opt into 1.5.0 prereleases. Every comparator still applies:
`=1.4.0-beta.1` remains exact. A stable range or `*` alone excludes prereleases.
Build metadata is accepted and ignored when comparing requirements; the lock
still identifies exact selected source, and digest mismatches still fail.
Equal-precedence fresh release candidates with different contents are diagnosed
unless a patch preference resolves them; an existing lock never licenses silently
substituting different contents. A satisfying lock is not
updated merely because a range admits a newer release.

The owner chose Cargo-style coexistence of incompatible package versions in
P01. A graph may contain both `http -> bytes ^1.0.0` and
`archive -> bytes ^2.0.0`, even when either edge is public. Prefer a shared
eligible version when requests can unify; retain a satisfying lock before
selecting newer releases. A missing eligible release remains a resolution error.
Each edge identifies one selected instance. P02b requires one selected release
per compatibility line for requirements from the same package release source:
`1.x` is one line, `0.4.x` another, and each `0.0.patch` is its own line.
Prerelease/build suffixes do not split these groups. Thus `=1.4.0` and `=1.5.0`
conflict even if both edges are private. The resolver considers permitted
alternative releases before reporting failure; a broad range may instead choose
an incompatible line. A lock is satisfying only if it also respects this rule.
Duplicate versions across incompatible lines are visible in
graph/update diagnostics and may increase compilation and linked-code costs.

Nominal types, logical declarations and permissions from the two instances are
distinct. A v2 Buffer cannot be passed where v1 Buffer is required merely because
its layout matches. Re-exports preserve that distinction; public authorization
of v1 is not authorization of v2. Checked conversion or agreement on a shared
instance is required at an API boundary. Coherence uses the resolved instances.
Native libraries and other genuine singleton resources still need explicit
constraints; their detailed mechanism remains in the build/native decision.

P03 adds additive feature requests alongside exact cfg selections. Within one
build context, requests for the same selected instance combine by union; differing
requests do not create per-caller copies. Exact cfg conflicts still diagnose and
cannot be solved by cloning an instance. Feature declarations participate in
candidate selection, including off-platform requirements: an otherwise matching
locked version is insufficient if it lacks a newly required feature. Local groups and automatic defaults follow P03a;
host/target/test context boundaries follow P03b, and optional activation/forwarding
follows P05. Requirements and prerelease matching are decided in P02; compatible-line unification is P02b.
P17 permits distinct explicit snapshots with the same version label to coexist;
their nominal types and permissions remain distinct. Equivalent selectors reaching
the same identity/repository snapshot/subdirectory share an instance. Release-range
requirements still unify per compatibility line. Fetched path edges keep their
containing snapshot; they cannot silently bind to another same-version release.
Changing features or exact cfg alone never manufactures another instance.

One root lock covers the full resolution closure, including all workspace member,
crate, dev, optional and platform requirements and feature availability. Records
retain conditions, declared requests and selected immutable instances; each build
context derives its effective features and exact cfg from those records and locked
manifests. A previously unbuilt context is not itself a reason to edit the lock.
Derived graph caches are nonauthoritative. This does not enable all cfg values or
features in a compilation or waive selected-program proof checking.
Each edge records its exact selected instance when multiple versions coexist.
Dependencies' own locks do not dictate consumer versions. A library can still
commit a development lock. Unused records may remain in the root lock; building
one target does not activate all recorded edges. --locked requires sufficient
records and forbids resolution changes, --offline uses only available local
metadata/source, and --frozen combines them. A moved tag cannot alter a locked
build; a digest mismatch fails. Locking source does not pin compilers, target
SDKs or native libraries, and does not guarantee availability or byte-identical
machine code. Vendored sources must retain identities and integrity metadata.

Workspace membership follows Cargo's familiar forms: member globs and literal-directory exclusions,
recursive in-tree path dependencies, and a root package when present. A workspace
source definition alone is not a dependency and enrolls nothing. package.workspace
can explicitly locate a non-ancestor root which lists the member. An excluded
package can stand alone; any other unlisted package under an enclosing workspace
is an error. Conflicting ownership fails. Local workspaces may span sibling
directories; fetched workspace metadata cannot escape its repository snapshot.

P08 separates selected packages from the owning resolution root. Root invocations
use default-members when supplied; otherwise a root package selects itself and a
virtual root selects all members. An explicit member manifest selects that member;
-p/--package and --workspace override defaults. This changes build selection, not
private access or the separately reviewed resolution closure.

Workspace inheritance is explicit per field or dependency entry. For example:

```toml
# Workspace root
[workspace]
members = ["crates/*"]
exclude = ["crates/experiments"]
default-members = ["crates/codec"]
[workspace.package]
version = "1.2.0"
license = "MIT"
[workspace.dependencies]
bytes = { path = "crates/bytes", features = ["base"] }
```

```toml
# crates/codec/Proverb.toml
[package]
name = "codec"
version.workspace = true
license.workspace = true
[lib.dependencies]
bytes = { workspace = true, default-features = false, public = true }
```

The inherited path is relative to the workspace root. Only codec's library gains
that edge; placing it in package dependencies would share it with all crates.
The base feature remains enabled; disabling defaults affects that entry's request,
not another active edge's requests. Expansion precedes every existing duplicate,
platform, optionality, dev and public-edge check. An identical normalized exact cfg restatement is allowed. A different set is
rejected, preserving the workspace definition as the source of the request. Fetched
packages read definitions from their own snapshot, not their consumer's workspace.

Invoking from a member's subdirectory, selecting its directory, using
--manifest-path, or selecting the member at the workspace root uses the same
workspace Proverb.lock and build-cache context. The selected package remains the
command's subject, the recipient of root feature flags and the destination of
package edits. Root-only candidate patches come
from the owning workspace, not a member-local table. Reading a dependency's own
workspace metadata does not replace the consuming command's root or create a
separate dependency lock. Shared acquisition/artifact stores may still reuse equal
inputs under pkg.cache.

Selecting codec does not by itself compile an unrelated transport member or the
workspace root package. P11 nevertheless resolves all members into the root lock.
Membership alone does not activate their build features or bodies.

P18 replaces forced overrides with candidate patches:

```toml
[patch."https://github.com/acme/codec.git"]
codec_fix = { package = "acme.dev/codec", path = "../codec-fix" }
```

The patch supplies candidates for that authorized original release source, with
matching canonical identity and explicit replacement provenance. A replacement
Git source selects a snapshot (default branch if omitted) and treats version as
an assertion; this supplies a candidate rather than a new release-range dependency.
It creates no import alias. A fresh resolution prefers a patch over an original candidate with
the same full version; other constraints and version preferences still apply.
A 1.5 patch cannot satisfy =1.4.0. A newer patch can remain unused under a satisfying
older lock, with a diagnostic; update may select it. Replacing selected source is
a lock change, never permission to reinterpret the old record. Multiple entry
labels can offer distinct versions, not conflicting replacements at one version.
Explicit snapshot and path requirements are preserved; change their declaration
explicitly to select a different source. This is an intentional boundary on the
Cargo-style patch model. Member/dependency tables cannot override the consuming
root. Cross-identity substitution is unsupported, and old overrides syntax gets
migration guidance. Mirrors do not change contents or nominal identity.

### Public/private dependencies and public signatures

The six rules from RFC 0001 are folded here, retaining private-by-default and
transitive public authorization. Their graph nodes now identify resolved crates,
not entire packages. A public edge permits exposing the target crate in APIs;
it grants neither access to its private items nor possession of its permissions.
Another all-public path may authorize an otherwise private direct dependency.
A sibling binary's public edge cannot authorize its library's API exposure.

P06c3 limits this exposure check to library APIs. Ordinary pub declarations in
binary or test executables need no public-path authorization, including a
cfg(test) pub helper in a library's unit-test executable. Direct-alias requirements
and item privacy still apply; typing, proofs, contracts and ownership are checked
normally. The normal library built for an executable dependency retains its API
check with test unset, and default test execution still includes independent
production validation. Strict manifest field validation remains applicable even
when a public field has no exposure-check effect on an executable. Separately
published C signatures/layouts retain their existing exposure obligations; pub
alone does not authorize C publication. P15 supplies fixed public-path authorization
through the automatic own-library edge for an executable's explicitly published C
signature/layout. Its public C-eligible library types need no local-crate override.
Continue only through that library's public dependency edges; private transitive
edges remain private. Source access, exact-instance identity, C eligibility, complete
layout and permission checks still apply. This is separate from the ordinary
executable exemption and does not publish anything automatically.

```proverb
// Allowed when this crate has a public dependency path to bytes.
pub fn decode(input: bytes::Bytes) -> Message;
pub use bytes::Bytes;
```

P15 checks the effective client-visible semantic surface of a library, with hard
errors for missing dependency authorization. Start from public exports/re-exports
and client-selectable trait implementations; follow parameter/results, public
fields/methods, bounds, associated types/constants, models, contracts, permissions
and published laws to a fixed point. Explicit C publication is also an exposure
root regardless of the source module's public path. Public declarations inside
unreachable private modules do not count merely for saying pub; externally usable
exports do count even when unused. A public type reached through a signature or
associated result counts even when callers only infer its identity. A private
module around a client-visible impl cannot hide it. Transparent aliases and
re-exports preserve identity; neither can conceal exposure. A visited declaration
index suffices; no caller/body reachability analysis is involved.

For example, mod internal { pub fn decode(x: wire::Packet) { ... } } alone can
keep wire private. Adding pub use internal::decode makes wire part of the public
surface. A hidden pub result type's public wire field also exposes wire when that
result is returned by a public function. Hidden ordinary/proof bodies and purely
private representation keep their existing treatment. A consumer of codec
may spell codec::Bytes through its direct codec edge; spelling bytes::Bytes
requires a direct bytes alias. Inferred values need no additional alias.

Private runtime fields and equally private structural-model fields alone do not
expose their implementation dependency. Public class properties and exposed
model types still do. Ordinary function bodies and proof helpers remain private
implementation/proof-replay inputs. Explicit logical opening follows RFC 0008
and records a body dependency without publishing a new signature guarantee. A generated C
header can expose a private source field's type through an obligatory public layout.

These violations are hard errors, not optional lints. Diagnostics show the
originating crate, exposed declaration and shortest missing
authorization path, with the manifest edge that needs changing. The compiler may
reuse a client's type/proof checks if its actual semantic dependencies are equal.
Private visibility does not remove layout, impl-index, proof-replay, specialization
or linking dependencies. Package/repository fetch granularity does not become
the unit of compiler invalidation. No measured speedup is claimed by this record.

Nominal-identity fixtures cover both distinct local package locations and
coexisting releases of one canonical identity. Resolution can admit both
versions while type checking rejects a value crossing their nominal boundary;
public authorization also distinguishes those exact instances.

### Preserved policies and remaining packaging work

This consolidation retains source distribution with ordinary checking, a selected-
build inventory of trusted foreign contracts, and the distinction between source
provenance and proof correctness. It creates no trust entry. A package does not
silently install OS dependencies or establish ABI validity by name. Optional
future registry policies (immutable archives, authorized namespace ownership,
yank retention and publication checks of packaged dependency closures) remain
background constraints from the predecessor record, not a registry API here.

P19 permits explicitly declared host build tasks for code generation and native
compilation. A selected build schedules them automatically; fetching/resolving
metadata never executes them. Tools and dependencies must be described before
execution. File/environment inputs, outputs and subprocess access are declared
and enforced, with no ambient network or system-package installation. Tasks
cannot rewrite the resolution graph or manifests, or inject undeclared cfg.
Generated outputs have task provenance, a confined output area and normal checking;
ordinary #[path] cannot become an escape from package source containment. Failure
or unavailable enforcement is an error, never permission to run unrestricted.

A schema task can reuse its output after an unrelated source edit, but must rerun
when a relevant schema, tool, environment value, cfg/feature or target input changes.
Clock/randomness must be controlled or explicit inputs, not hidden cache inputs.
This declaration/enforcement boundary is the principal caching difference from
Cargo build scripts. Cargo already provides incremental compilation and script
rerun hints; complete, enforced inputs aim to make reuse more reliable. No measured
speedup or implemented sandbox is claimed. Manual external generation is simpler
for the package tool but harder to reproduce; unrestricted scripts offer flexibility
at the cost of an incomplete input boundary.

Native link identities are separate from package identities. Enforce one provider
per declared identity in each selected linked artifact, not across unrelated
workspace outputs. Two executables may use different SSL providers; one cannot
combine competing providers of the same declared identity. Repeated references
to one provider deduplicate. This intentionally differs from Cargo's resolver-wide
links constraint. It is not an ABI or arbitrary dynamic-loading proof. Native
SDK/compiler/linker/header inputs and versions belong to explicit build/cache
provenance; a source lock alone does not pin them or validate trusted contracts.

P24 preserves current lib/bin/test roots, prelude, capability rules and reserved
bang forms. Follow Cargo naming/layout when examples, benches and further artifact
kinds are added. This RFC does not introduce a benchmark harness, doctests,
proc macros, core/std split, no_std, Rust editions or additional backend support.
Unsupported behavioral fields are diagnosed. std availability implies neither an
ambient allocator nor a forced OS runtime; freestanding claims require a concrete
backend/library slice. Simultaneous target builds use the independent contexts
specified below.

[package-formats](../../issues/package-formats.md) records the exact task declaration,
output reference, enforcement and task-dependency resolution protocol; native
provider/toolchain fields; target capabilities and output formats; and discovery,
source-key, lock/digest, submodule/offline and publication encodings. Task protocols
must settle how declared host requirements join the P11 metadata closure without
executing code or inventing conditional dependency syntax. Those are prerequisites
before support is advertised, not implicit decisions from synthetic fixture data.
No predecessor operational scenario is relabelled as an executed package test.

### Conditional compilation

Use Rust-shaped attributes and Boolean predicates to gate syntactic forms:

```proverb
#[cfg(all(test, not(target_os = "windows")))]
mod process_tests;

#[cfg(backend = "vector")]
mod vector;

#[cfg(not(backend = "vector"))]
mod scalar;
```

`true`, `false`, `all`, `any`, unary `not`, flags and key/value predicates are
allowed, with trailing commas and ordinary or raw strings, including matching
raw-string hash delimiters. A pair of
cfg attributes means conjunction. Unknown keys/values are errors even when that
inline declaration is inactive. Compiler-owned target facts describe the target,
not the host. The built-in inventory follows Rust where facts have a Proverb
meaning: target architecture/OS/family/vendor/environment/ABI/endian/pointer
width, enabled target features, supported atomic widths, `unix`, `windows`,
`test` and `debug_assertions`. `panic = "abort"` describes the current runtime;
`proc_macro` is false while that crate kind is unsupported. These names are
compiler-owned and cannot be forged through `--cfg`. The reserved `feature` key
takes permitted names from `[features]` and enabled values from resolved feature
requests. User-defined exact options are declared in the manifest:

```toml
manifest-version = 1

[package]
name = "sample"
version = "0.1.0"

[cfg]
flags = ["trace"]

[cfg.values]
backend = ["scalar", "vector"]
```

A key can have several selected values; predicates test membership, not an
implicit mutually exclusive enum. Libraries requiring exactly one backend must
make their selected declaration set reject invalid combinations. The first CLI
syntax is `--cfg trace` and `--cfg 'backend="vector"'`, scoped to the selected
package. Dependency tables may specify their own `cfg` list. The resolved graph
records the exact cfg set for each package instance; conflicting exact requests
are errors. Features use their separate union rule below. Arbitrary cfg values
are not features, and disagreements cannot create per-caller instances. `test` is compiler-owned and cannot be set by a
user cfg flag to turn dependencies into test builds.

P03's core feature form is:

```toml
# In codec/Proverb.toml, with no default or forwarding declarations:
[features]
json = []
compression = []
```

One caller requests `features = ["json"]`; another requests
`features = ["compression"]` from the same codec version. In one normal target
build context, codec enables both and both callers see the shared build.
Empty/omitted lists add no explicit requests; they are not a veto. Only active
crate edges contribute to the enabled set, and names refer to the dependency's
declarations. Candidate metadata must nevertheless satisfy requests from the
whole resolution graph, including off-platform requirements under P04b. If no
eligible release declares a requested feature, resolution fails with the request
chain. Unknown source `cfg(feature = "name")` values are also errors.

`#[cfg(feature = "json")] mod json;` sees the effective union. The whole selected
program is checked normally. Additivity is a library API discipline, not a new
proof rule, a restriction on cfg's boolean grammar, or a promise that every
combination succeeds. A feature can activate a conflicting impl or an invalid
proof; the combined build then fails. Exact choices such as `backend = "scalar"`
versus `backend = "vector"` stay in ordinary cfg and must agree. Users cannot
inject feature selections through `--cfg` or `[cfg.values]`.

Proof/code/discovery caches record effective features and build context. Another
caller's feature may invalidate cached lookup absence; previously checked
subsets cannot be reused unless their actual dependencies remain equal.
Local groups/defaults follow P03a below and context boundaries follow P03b.
Dependency activation/forwarding follows P05 below.

P03a adds local feature groups and defaults:

```toml
[features]
default = ["json"]
full = ["json", "compression"]
json = []
compression = []
```

Enabling full enables the names full, json and compression. Expansion is a
least fixed point, so repeated references add nothing and indirect cycles
terminate. A direct self-reference is rejected, matching Cargo; unknown local
members are errors even in unrequested groups. P05 adds dependency entries and
synthesized optional-dependency features to this expansion.

An active inter-package requirement requests the dependency's default group if
it exists. `default-features = false` removes that edge's automatic request only.
For example, one edge requesting compression with defaults disabled and another
ordinary edge yield default, json and compression in the shared build. Explicit
`features = ["default"]` can re-enable the group on an opted-out edge. A missing
default declaration is harmless for the automatic request but remains an error
when explicitly requested by name. Empty declared default groups still enable
the default name. This is manifest activation policy, not special cfg grammar.

The root normally requests its own default group. `--no-default-features` removes
that automatic root request; `--features json,compression` (or a quoted space-
separated list, or repeated flags) adds explicit local requests. With several
selected packages, a bare feature name applies to each selected package that
declares it. `--features codec/fast` requests `fast` only in the selected package
named `codec`. A missing match or ambiguous qualified package name is an error.
Root flags do
not forward names or disable dependencies' automatic requests. Same-package
binary-to-library edges add no independent default request, so selecting a binary
with --no-default-features does not accidentally re-enable its library's defaults.
Another active inter-package edge may still request a package's default; opt-out
never becomes a veto. Feature inspection explains the enabling edge/root and
local group path. The precise command/output format for that inspection is tooling
work, not a new feature-selection mechanism.

P05 adds optional dependencies and feature forwarding:

```toml
[dependencies]
json = { package = "acme.dev/json", version = "^1", optional = true }

[features]
json_support = ["dep:json"]
fast_json = ["json_support", "json/simd"]
diagnostics = ["json?/diagnostics"]
```

Without activation, the json requirement contributes no build alias, dependency
features/defaults, exact cfg requests or source/proof work. json_support activates
it; fast_json also enables its simd feature. diagnostics alone does not build it:
its weak request is applied only if another feature activates this package's json
requirement. The two feature requests may arrive through different callers of the
same package and combine normally. Another package independently building json
is insufficient to activate this package's optional edge. Include deferred weak
requests as their edges activate while computing the additive closure; declaration
order is irrelevant.

Activation conjoins with platform/kind/crate selection. It cannot activate a
Windows-only edge on Linux, transfer a sibling-only dependency to another crate,
or change private/public authorization. Ordinary edge defaults and explicit
requests apply when activated, including default-features=false. Non-optional
dependencies need no feature activation. Development dependencies cannot be
optional, but strong forwarding to them applies when the test graph selects them.
P07 also allows a normal optional entry and a mandatory dev entry to share a key.
A weak alias?/feature request requires an optional declaration for that key, then
forwards through eligible entries already active in this consuming package and
context. Thus a selected dev entry receives the request without activating the
normal optional entry or its local feature. The normal entry's own features,
defaults and exact cfg requests remain absent until it is activated. Presence of
the instance only through another consuming package still cannot satisfy this
local weak-forwarding condition.
The declared host-task boundary above leaves its concrete protocol to package-formats. P11 includes disabled root optional
requirements in resolution/locking; build activation still follows P05 and P03b.
P04b retains off-platform requirements even when they have no current build edge.

Cargo's implicit convenience is retained: an optional json dependency synthesizes
json = ["dep:json"] unless an explicit json feature exists or dep:json appears
anywhere in the feature table. Suppression applies even when that group is off.
The example exposes json_support, not an implicit json feature. An explicit
json = ["dep:json"] remains legal. An explicit same-named group is not silently
augmented with activation; an optional dependency must still be mentioned by a
dependency activation/forwarding entry after synthesis. For an eligible optional
edge, strong json/simd also enables an existing local json feature and expands
its members; it does not invent a suppressed name. dep:json by itself creates
no local feature cfg value. Recommend explicit dep: entries in documentation so
public feature names need not expose implementation dependency aliases.

Forwarding uses the exact manifest dependency key, not its package's published
name or a normalized source identifier. Thus json-lib/simd forwards through the
entry json-lib, whose source alias is json_lib. Shared and crate-local entries
can supply these keys; feature declarations do not widen their scope. Unknown local names/dependency keys,
malformed entries and optional-only syntax applied to non-optional dependencies
are errors even in unused groups. Forwarded feature availability is checked in
candidate resolution when its request participates, including all root feature
groups under P11. Only the actual selected build is typed and proved.
The source guards for optional APIs remain ordinary structural cfg.

P03b sets feature-union boundaries for a validation graph with one selected
target platform: requests share a union per package instance and compilation role. Host
tools and their transitive dependencies are separate from target libraries even
on a native build where platform triples coincide. Inactive platform edges add
neither explicit nor default requests. Declared host tasks follow the P19 boundary
above; proc macros remain deferred. Platform tables follow P04a.

P24 treats simultaneous target builds as independent invocations sharing acquisition,
source resolution and eligible caches. Each target computes its own feature union,
exact cfg and selected program, with its own host-tool context. Linux requests do
not enable Windows features; batching also cannot widen either host-tool union.
Identical host work may reuse equal artifacts, but equal host triples alone do not
establish equal inputs. Conflicting exact cfg requests within one context still
fail; there are no per-caller instances to evade them. The source lock is shared.

A test graph combines active development requests with ordinary requests in the
same target context. For example, app depends on codec without JSON, while its
dev helper depends on codec with JSON. Both app's unit tests and its normal library
used by integration tests can see codec with JSON. That library keeps test=false;
feature union does not add dev aliases to it or enable dependency tests. A
transitive dependency's own dev requirements stay inactive unless its own tests
are selected. There are no per-caller feature copies within a context.

The default test command also checks and proves the selected production targets
using a separate graph with development edges removed and feature requests
recomputed, retaining the selected root feature flags. If ordinary app code
unconditionally calls codec::json(), that production validation fails even when
the test graph succeeds. A test=false library using test-expanded features is not
sufficient production validation. This promises the selected production graph,
not all possible features or an independent build of every package in isolation.

This can require different artifacts for unit tests, integration dependencies and
production checking. Separate production validation requires checking/proving;
it does not by itself require code generation or another executable. Cache
sharing requires equal actual inputs under cfg.identity; a test-only body edit
can retain unchanged production checking/proof results. The additional cold work
is the deliberate cost of catching a feature-masked production error.

Cfg also applies to fields, variants, parameters, individual trait/impl members,
statements, expressions and the corresponding construction and pattern forms.
The selected declaration determines the signature and layout checked by its users.
Keep needs/gives clauses together with their function. Selection operates on
whole syntactic forms, with no arbitrary token insertion.

The fixed built-in cfg! evaluates a declared predicate to a Boolean. In
`if cfg!(unix) { unix_only() }`, unix_only still has to resolve and check.
Use #[cfg(unix)] to exclude the call from another build. cfg_attr supplies
supported attributes before discovery and checking. For example,
`#[cfg_attr(unix, path = "posix.prvb")]` chooses a module file subject to source
containment. Unknown predicates in loaded source remain errors. General
cfg_select-style token selection is deferred.

A loaded file must parse even where inactive. False out-of-line modules are not
opened. Selection precedes name/type/proof checking: only the selected program
is checked and lowered. A failed proof in excluded code is not a failed build;
a failed proof in included code is. No assurance over all flag combinations is
claimed. CI should select the configurations a project supports.

### Test functions and return values

Both styles are ordinary checked code:

```proverb
use std::test::{TestResult, expect_eq};

#[test]
fn simple() {
    assert_eq!(actual(), expected(), "regression in decoder");
}

#[test]
fn fallible() -> TestResult {
    expect_eq(&actual(), &expected(), "regression in decoder")?;
    Ok(())
}
```

`#[test]` means discovery, shape validation and test-only inclusion. It requires
a named module-level function, no ordinary parameters, no type parameters and
a concrete result implementing the designated `std::test::Termination` trait.
Methods, local nested functions, logic functions and foreign declarations do
not qualify. Any module of the selected target can contain tests. An ordinary
helper needs its own cfg or a gated containing module to disappear in production.
`#[ignore("reason")]` changes scheduling, not checking.

The library protocol is schematically:

```proverb
pub enum Report { Passed, Failed(TestFailure) }

pub trait Termination {
    fn report(self) -> Report;
}

pub trait IntoTestFailure {
    fn into_test_failure(self) -> TestFailure;
}
```

Both traits permit linear Self; their methods have no ambient needs or extra
gives. Each implementation must consume its receiver and all owned resources
through checked code. The standard conditional Result implementation likewise
allows potentially linear T and E; default Discard bounds must not sneak in.

| Returned type | Interpretation |
|---|---|
| `()` | Passed |
| `Result<T, E>` where T: Termination and E: IntoTestFailure | Ok(t) calls t.report(); Err(e) becomes Failed(e.into_test_failure()) |
| `TestResult = Result<(), TestFailure>` | Structured failure data preserved by identity conversion |
| User-defined type implementing Termination | Its checked report method chooses the verdict |

This is nominal trait selection, not recognition of variant names or a method
named report. The trait does not prove that a test is meaningful: an implementation
can deliberately report Passed, just as a unit-returning test can assert nothing.
The protocol applies to tests; sharing it with main is a separate future decision.

IntoTestFailure is needed to consume errors safely. There is no blanket
Debug-based conversion that silently drops a linear error, and no overlapping
specialization for TestFailure. The initial std implementations are identity for
TestFailure and bounded formatting for u32 error codes. A custom error can
implement the consuming conversion explicitly, releasing its resources before
returning a failure. An error that requires an external permission must be handled
inside the test while that permission is available, or carry the required resource
in its owning return value. The harness grants none to report conversion.

TestResult, Report, Termination and the helpers are ordinary explicitly imported
std::test APIs, available outside test builds. They need not enter the global
prelude. expect_eq borrows its operands and returns TestResult; it neither aborts
on unequal values nor accumulates failures. `?` is ordinary propagation. Ignoring
an error does not secretly mark the test failed. A custom message is stored in
TestFailure along with location and available expected/actual renderings.

The first library uses bounded owned diagnostic storage, records truncation and
needs no ambient allocator. `TestFailure::message(&str)` copies a message into it.
More capable constructors must expose their allocation requirements. Reports
cannot retain references to test locals. Caller locations are supplied to designated
expect helpers; wrapper functions must forward SourceLocation explicitly. Ordinary
helpers do not capture expression text. Assertions below do so through fixed syntax.

A returned value is consumed by report exactly once. After conversion and cleanup,
the child runner consumes/serializes the Report using its own transport resources
and emits the final outcome. Aborting during report, error conversion, formatting
or cleanup fails the test. The parent additionally requires a normal successful
child exit. Returning Ok before cleanup is never enough to count as success.
Failure reporting remains enabled in release and when debug output is disabled.

The entry wrapper cannot fabricate permissions or facts. Today the accepted
executable-entry policy supplies no nonempty needs at all. Tests start with that
same restriction. If the separate root-capability design is accepted, test entries
may declare its allowed roots explicitly and receive exactly those. No false
proposition, PointsTo token or arbitrary resource is granted because this is a test.

An early return or ? must satisfy ordinary linear cleanup and using exits. RFC
0002's local try destination can retain an outer resource for explicit cleanup,
but remains a proposed dependency for that convenience. Test failure never
authorizes unwinding or implicit linear disposal. Abort ends the process without
running using exits. Parameterized registration, injected contexts, async test
adapters and expected-abort annotations remain deferred.

### Reserved built-in syntax and assertions

Reserve `name!(...)` for a fixed set of built-ins. This leaves room for a later
macro design without implementing one or giving user functions special powers.
Only bare identifiers and parentheses are supported initially; unknown names,
qualified forms and user definitions in the bang namespace are errors. An ordinary
function named assert or snap may coexist and cannot hijack a bang form.

| Form | Meaning |
|---|---|
| `snap!(x)`, `model!(x)` | Observe a runtime place without moving it |
| `final!(x)` | Name the value at the end of an exclusive borrow; existing pending-value restrictions apply |
| `held!(x)` | Consume an owned value into Held, with existing erasure semantics |
| `prove!(P)`, including `by e`, `by compute`, `by linear` | Existing checked proof forms |
| `cfg!(predicate)` | Evaluate a declared configuration predicate to a Boolean |
| `unfold!(call)` | Explicit proof-producing opening under RFC 0008; its authority and opacity rules are unchanged here |
| `debug!(f"...")` | Removable diagnostic output from observational place captures |
| `abort!()` | Terminate the process without unwinding |
| `assert!(condition[, message])`, `assert_eq!(a, b[, message])` | Checked library behavior with call-site diagnostics and controlled evaluation |

Bang denotes special syntax/capture/evaluation, not runtime effects, unsafety or
trust. Snapshots still grant no permission. held! still moves. prove! still needs
a proof. This is a spelling migration for those forms, not new logical power.

The ordinary library assert remains useful and has a checked body:

```proverb
fn assert(c: bool) gives(@c) {
    if !c { abort!(); }
}
```

The sketch follows today's abort policy; an accepted Abort capability would
appear in the ordinary signature and every wrapper would preserve that requirement.
The wrappers lower to checked branches/comparisons and library calls, never a
trusted proof-producing assertion primitive. Equality gives the comparison's
declared relation rather than snapshot identity.

Evaluate the condition once, or equality operands once left to right. Borrow
place operands for comparison and diagnostics; do not move a user's linear value
to print it. Temporaries still have ordinary cleanup obligations. Capture caller
location and operand text. A message is an f-literal or a StaticStr expression
(including a string literal); dynamic text can be captured by the f-literal.
Evaluate an optional message only on the failure path;
its expression still has to type/proof check there and satisfy the usual ownership
and permission requirements. A message cannot return, break, continue or use ?
to reach a destination outside its evaluation: a failure must not escape the
fatal path and become a passing test. Control flow wholly inside a nested loop,
closure or local try remains ordinary. Shared input borrows remain active until formatting
finishes. If diagnostics themselves abort, the test still fails.

debug! retains the existing f-literal grammar with place captures: it does not
accept an arbitrary statement block or side-effecting source expression. When
disabled, its formatting and output do not run, but the form is still checked.
It exports no proofs, ownership discharge or control-flow assumptions. This keeps
elision from accepting an otherwise invalid program. Assertions and failure
reporting always run, regardless of release/debug settings.

Fatal assertion diagnostics use an always-enabled adapter over the existing
diagnostic-output boundary, never removable debug! call sites. This extends the
use of that ambient diagnostic channel to failures; it is not permission for
ordinary program I/O and does not alter program-owned state. No trust table or
trusted declaration is changed in this proposed PR. On acceptance, reconcile the
debug naming in design/TRUST.md and the printing record explicitly; implementation
must audit the fatal-output adapter and harness protocol. No new proof axiom is
needed, and no allocation permission may be hidden in either adapter.

The affected rule patches use the new spellings. Other existing examples and
historical records retain their old syntax until the accepted migration; they are
not evidence of compatibility aliases. The mod.prelude table remains the
current compiler inventory, with its proposed removal stated explicitly; the
repository checks that inventory against the unchanged compiler. Plain model/snap/final/prove/debug/abort
calls cease to be built-ins under this proposal, but ordinary user functions with
those names remain legal. This PR does not rewrite main's decided fixtures.

### Harness, modes and CLI

Initial isolation is a bounded set of fresh child processes, one test per child.
Reuse compiled executables, not dirty process state. A unit-test executable
contains a private generated dispatch table keyed by test identity; the harness
invokes one entry, so test functions need not be public or foreign exports.
There is no executable per test and no proof bypass in the generated entry.

A child reports a framed structured outcome on a dedicated control channel.
Stdout/stderr are separately captured. Parent success needs both an explicit
successful outcome and a normal successful exit. Abort, signal, timeout, truncated
protocol, early process exit or malformed result are failures. Captured output is
bounded/spooled, so arbitrary printing cannot deadlock the control protocol.
Process creation failure is an infrastructure error, never a skipped passing test.
The timeout includes startup, and the harness reaps timed-out children. External
filesystem/network effects and detached child processes remain the test's problem;
fresh processes are isolation, not a sandbox or automatic rollback.

```sh
proverb test
proverb test --lib parser
proverb test --test public_api
proverb test -p sample --lib parser::tests::empty -- --exact --require-match
proverb test -- --list
proverb test --no-run
proverb test --jobs 4 -- --test-threads 8 --timeout 30s
proverb test -- --ignored
proverb test --no-fail-fast
```

People select packages and targets with Cargo-style flags and filter ordinary
module/function paths. Reports retain the full unique discovery identity.
Exact filtering compares paths in the selected scope. Zero results succeeds
by default, while --require-match makes zero selected tests an error. Invalid
package/target selectors remain errors. Build --jobs and harness --test-threads
control separate limits. The latter bounds child processes and accepts
--test-jobs as an alias. Watch and timeout extend the familiar interface.

The harness finishes the selected tests of a target even after a child fails.
By default a failed target stops subsequent target launches. --no-fail-fast
continues to the remaining targets, and any failure still fails the command.
Reports distinguish discovery/build success from an executed passing test.
Machine-readable output retains identity, status, duration and diagnostics.

Unit mode compiles the selected crate with test enabled. Integration tests are
separate crates depending on the normal library with test disabled. Dependencies
never inherit test, but the normal library used by integration tests participates
in the test graph's feature union. A default run independently checks production
source and its production feature graph, so test-only declarations or requests
cannot mask an invalid normal build. Any production check/proof failure fails the
command even if every test passes. Narrow commands select targets, not exemptions
from checking active bodies in them.

Worker process reuse is deferred. A fresh process costs more startup than a thread.
Measure that cost before adding
an explicitly weaker shared-process mode or worker reuse. On systems without a
process execution adapter, checking and no-run remain usable; running diagnoses
unsupported execution rather than silently switching to threads. Remote/device
runners are future tooling and must report their actual isolation guarantee.

### Compilation and the edit/run loop

1. Parse changed files; select cfg and collect module declarations/impl indices.
2. Build signatures independently of runtime bodies, including across module cycles.
3. Recheck only changed items and dependents of changed declarations/logical bodies.
4. Generate changed objects using the direct development backend; reuse unchanged
   code and metadata. Dev inlining/specialization is bounded and records dependencies.
5. Relink only affected test executables, then run the selected tests in fresh children.

A watch service keeps compiler/query state warm. Discovery has its own cache and
need not rerun after a body-only edit. Module-private declarations can occur in
internal signatures needed by descendants without becoming public API. Do not
hash an entire crate body as the dependency of each item. Lookups, negative
lookups and impl choices require index dependencies in addition to textual
signature dependencies.

Configuration and target identity are always part of artifact validation. Identical
unaffected items can share work after relevant dependencies are established equal;
blind reuse across test/non-test is unsound. An inline edit still reparses its file,
but need not reprove unchanged items. An out-of-line excluded test module need not
be read at all. Execution filtering never means unchecked active test bodies, and
cached successful runs are not presented as fresh runs.

Performance acceptance measures separate parse/check/proof/codegen/link/startup/run
costs for: one test-body edit, one helper-body edit, one public-signature edit, one
cfg change, no-op warm rerun and cold build. Compare one large module with many
small modules at fixed item count. Report recomputed item counts and dependency
reasons alongside times; no speedup number is claimed in this RFC.

### Scope::Needs companion change

The agreed API is a call-scoped permission requirement:

```proverb
trait Scope {
    type Needs;                       // a permission, or empty ()
    type Key: Logical;
    type Inside<k: Key>;
    type Token<k: Key>;

    fn enter(&self) -> (k: Key, x: Inside<k>)
        needs(&mut Needs)
        gives(Token<k>);
    fn exit<k: Key>(&self)
        needs(&mut Needs, Token<k>);
}
```

Needs is available before entry and again at every inserted exit. Each mutable
borrow lasts for the call only. The body can borrow it between those calls; the
scope's descriptor itself remains shared-held. No mutation through a shared
receiver and no stored second-class borrow is authorized. The entered token
remains separately pinned until exit. Empty Needs = () keeps ordinary lending
unencumbered; the companion patch must explicitly define empty mutable requirement
discharge rather than accidentally generalizing shared tuple decomposition.

Two motivating library sketches are enough; broader benchmarks/profiles are out
of scope. BlockTimer keeps an immutable clock/handle descriptor and runtime
snapshots/reports in separately owned stable storage governed by TimerAccess.
Entry and exit borrow that permission to read a monotonic clock and mutate the
report. Timestamp bytes are runtime data, never hidden inside an erased token.
The implementation needs an ordinary checked clock API backed by a platform
adapter; this record adds no trusted clock declaration.

The allocation scope similarly governs stable storage containing an actual
TrackingAllocator<A>. It exposes a scoped accessor yielding an ordinary mutable
view of that wrapper through AllocationAccess. Existing allocator operations
update wrapper counters. No Allocator trait change is needed and no permission
by itself contains runtime counters. Count successful allocations, their requested
bytes, and frees through the wrapper only; no RSS, foreign allocations or
OS-wide hooks are claimed. Preserve the underlying allocator/block identity.
Entry snapshots cumulative counters; exit computes deltas. Nesting uses distinct
snapshots, never counter resets, and reports inclusive activity. Allocation size
and counter overflow need explicit checked/widened representation in the library.

The intended caller shape, with setup/ownership and clock/allocator types omitted,
is a library sketch rather than executable source:

```proverb
using _ = timer {
    using alloc = allocations {
        do_work(&mut alloc.allocator());
    }
}
let elapsed = timer.result();
let counts = allocations.result();
```

The allocator borrow ends before exit borrows AllocationAccess again. Result
accessors use the same ordinary permission rules. Outer timing includes inner
instrumentation overhead. Reports are stored, not returned from exit; the using
block continues to return its body's value. Fallible initialization happens
before entry. An exit that cannot obtain a measurement records that condition
for later result inspection; it cannot replace the body's result or propagate
an error through the fixed exit signature. Abort need not produce a report.

## Rules

| Rule | Examples |
|---|---|
| `cfg.target-contexts` | `litmus-packages/packaging/multi-target-contexts.accept.json` |
| `pkg.native.providers` | `litmus-packages/packaging/native-providers.accept.json`, `litmus-packages/packaging/native-providers.reject.json` |
| `pkg.build-task.outputs` | `litmus-packages/packaging/build-task-output-boundary.reject.json`, `litmus-packages/packaging/generated-source-check.accept.json`, `litmus-packages/packaging/generated-source-check.reject.json` |
| `pkg.build-task.inputs` | `litmus-packages/packaging/build-task.accept.json`, `litmus-packages/packaging/build-task-undeclared-input.reject.json`, `litmus-packages/packaging/build-task-output-boundary.reject.json` |
| `pkg.build-task` | `litmus-packages/packaging/build-task.accept.json`, `litmus-packages/packaging/build-task-unsupported.reject.json` |
| `mod.coherence.orphan` | `litmus-packages/code-organization/orphan-local-argument.accept.json`, `litmus-packages/code-organization/orphan-local-argument.reject.json`, `litmus-packages/code-organization/orphan-covered-parameter.accept.json`, `litmus-packages/code-organization/orphan-covered-parameter.reject.json`, `litmus-packages/code-organization/orphan-foreign-wrapper.reject.json`, `litmus-packages/code-organization/orphan-alias.reject.json`, `litmus-packages/code-organization/orphan-sibling-crate.reject.json`, `litmus-packages/code-organization/orphan-local-union.accept.json` |
| `pkg.dependency.sources` | `litmus-packages/packaging/dependency-source-family.accept.json`, `litmus-packages/packaging/dependency-source-family.reject.json`, `litmus-packages/packaging/resolution-workspace-scope.accept.json` |
| `pkg.git.instances` | `litmus-packages/packaging/git-default-and-short-revision.accept.json`, `litmus-packages/packaging/git-same-version-snapshots.accept.json`, `litmus-packages/packaging/git-same-version-snapshots.reject.json`, `litmus-packages/packaging/patch-preserves-snapshot.accept.json`, `litmus-packages/packaging/git-release-ambiguity.reject.json`, `litmus-packages/packaging/exact-revisions.accept.json` |
| `pkg.resolve.scope` | `litmus-packages/packaging/resolution-workspace-scope.accept.json`, `litmus-packages/packaging/resolution-workspace-scope.reject.json`, `litmus-packages/packaging/resolution-feature-availability.reject.json`, `litmus-packages/packaging/resolution-lock-contexts.accept.json`, `litmus-packages/packaging/binary-only-fetch.reject.json`, `litmus-packages/packaging/platform-resolution-unused.reject.json`, `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/platform-resolution-unused.accept.json`, `litmus-packages/packaging/resolution-inactive-cfg.accept.json` |
| `mod.use.glob` | `litmus-packages/code-organization/glob-imports.accept.json`, `litmus-packages/code-organization/glob-imports.reject.json`, `litmus-packages/code-organization/glob-reexports.accept.json`, `litmus-packages/code-organization/glob-private.reject.json`, `litmus-packages/code-organization/glob-self.reject.json` |
| `mod.path` | `litmus-packages/code-organization/module-path.accept.json`, `litmus-packages/code-organization/module-path.reject.json`, `litmus-packages/code-organization/module-path-boundary.reject.json` |
| `pkg.metadata` | `litmus-packages/packaging/workspace-inheritance.accept.json`, `litmus-packages/packaging/manifest-conventions.accept.json`, `litmus-packages/packaging/manifest-metadata-type.reject.json` |
| `pkg.workspace.inheritance` | `litmus-packages/packaging/workspace-inheritance.accept.json`, `litmus-packages/packaging/workspace-inheritance.reject.json`, `litmus-packages/packaging/workspace-inheritance-override.accept.json`, `litmus-packages/packaging/workspace-inheritance-duplicate.reject.json`, `litmus-packages/packaging/workspace-inheritance-cfg.reject.json`, `litmus-packages/packaging/workspace-inheritance-cfg.accept.json` |
| `pkg.workspace.selection` | `litmus-packages/packaging/workspace-default-members.accept.json`, `litmus-packages/packaging/workspace-default-members.reject.json`, `litmus-packages/packaging/workspace-discovery.accept.json` |
| `mod.module` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json` |
| `mod.names.collision` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json`, `litmus-packages/code-organization/use-tree.accept.json`, `litmus-packages/code-organization/glob-imports.accept.json` |
| `mod.no-declaration` | `litmus-packages/code-organization/out-of-line.accept.json`, `litmus-packages/code-organization/out-of-line.reject.json`, `litmus-packages/code-organization/nested-directory.accept.json`, `litmus-packages/code-organization/directory-root.accept.json`, `litmus-packages/code-organization/module-path.accept.json` |
| `mod.vis` | `litmus-packages/code-organization/descendant-private.accept.json`, `litmus-packages/code-organization/descendant-private.reject.json`, `litmus-packages/code-organization/ancestor-restriction.accept.json`, `litmus-packages/code-organization/ancestor-restriction.reject.json`, `litmus-packages/code-organization/crate-privacy.accept.json`, `litmus-packages/code-organization/crate-privacy.reject.json`, `litmus-packages/code-organization/relative-restriction.accept.json`, `litmus-packages/packaging/own-library-crate-item.reject.json`, `litmus-packages/packaging/own-library-private-item.reject.json` |
| `mod.vis.default` | `litmus-packages/code-organization/descendant-private.accept.json`, `litmus-packages/code-organization/descendant-private.reject.json` |
| `mod.vis.fields` | `litmus-packages/code-organization/descendant-private.accept.json`, `litmus-packages/code-organization/descendant-private.reject.json`, `litmus-packages/code-organization/field-effective-visibility.accept.json`, `litmus-packages/code-organization/field-effective-visibility.reject.json` |
| `mod.vis.method` | `litmus-packages/code-organization/method-private.accept.json`, `litmus-packages/code-organization/method-private.reject.json` |
| `mod.names.lookup` | `litmus-packages/code-organization/parent-path.accept.json`, `litmus-packages/code-organization/parent-path.reject.json`, `litmus-packages/code-organization/glob-imports.accept.json`, `litmus-packages/code-organization/glob-imports.reject.json` |
| `mod.use.file` | `litmus-packages/code-organization/parent-path.accept.json`, `litmus-packages/code-organization/parent-path.reject.json`, `litmus-packages/code-organization/use-tree.accept.json` |
| `mod.use` | `litmus-packages/code-organization/module-import.accept.json`, `litmus-packages/code-organization/module-import.reject.json` |
| `mod.use.namespaces` | `litmus-packages/code-organization/module-import.accept.json`, `litmus-packages/code-organization/module-import.reject.json`, `litmus-packages/code-organization/use-tree.accept.json`, `litmus-packages/code-organization/glob-imports.accept.json` |
| `mod.use.clash` | `litmus-packages/code-organization/module-import.accept.json`, `litmus-packages/code-organization/module-import.reject.json`, `litmus-packages/code-organization/use-tree.accept.json` |
| `mod.vis.local` | `litmus-packages/code-organization/re-export.accept.json`, `litmus-packages/code-organization/re-export.reject.json`, `litmus-packages/code-organization/glob-reexports.accept.json` |
| `mod.vis.signature` | `litmus-packages/code-organization/public-contract.accept.json`, `litmus-packages/code-organization/public-contract.reject.json`, `litmus-packages/code-organization/field-effective-visibility.accept.json`, `litmus-packages/packaging/api-hidden-pub.accept.json`, `litmus-packages/packaging/api-inferred-type.accept.json` |
| `mod.prelude` | `litmus-packages/code-organization/prelude-shadow.accept.json`, `litmus-packages/code-organization/prelude-shadow.reject.json`, `litmus-packages/code-organization/bang-namespace.accept.json`, `litmus-packages/code-organization/builtin-import.reject.json` |
| `mod.vis.trait` | `litmus-packages/code-organization/trait-visibility.accept.json`, `litmus-packages/code-organization/trait-visibility.reject.json` |
| `mod.package` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/crate-privacy.accept.json`, `litmus-packages/code-organization/crate-privacy.reject.json`, `litmus-packages/packaging/one-library.accept.json`, `litmus-packages/packaging/one-library.reject.json` |
| `mod.package.name` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/crate-privacy.accept.json`, `litmus-packages/code-organization/crate-privacy.reject.json` |
| `org.targets` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/targets.reject.json`, `litmus-packages/code-organization/target-kinds.accept.json`, `litmus-packages/code-organization/target-kinds.reject.json`, `litmus-packages/code-organization/target-discovery.accept.json`, `litmus-packages/code-organization/renamed-target.accept.json` |
| `mod.cycles` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/crate-cycle.reject.json`, `litmus-packages/code-organization/module-cycle.accept.json` |
| `mod.impl.package` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json`, `litmus-packages/code-organization/foreign-inherent.reject.json` |
| `mod.coherence` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json`, `litmus-packages/packaging/resolution-workspace-scope.accept.json`, `litmus-packages/code-organization/orphan-local-argument.accept.json`, `litmus-packages/code-organization/orphan-overlap.reject.json`, `litmus-packages/code-organization/impl-associated-overlap.accept.json`, `litmus-packages/code-organization/impl-associated-overlap.reject.json` |
| `gen.impl.coherence` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json`, `litmus-packages/packaging/resolution-workspace-scope.accept.json`, `litmus-packages/code-organization/orphan-local-argument.accept.json`, `litmus-packages/code-organization/orphan-local-argument.reject.json`, `litmus-packages/code-organization/orphan-overlap.reject.json`, `litmus-packages/code-organization/impl-associated-overlap.accept.json`, `litmus-packages/code-organization/impl-associated-overlap.reject.json` |
| `mod.method.own` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json`, `litmus-packages/code-organization/trait-in-scope.accept.json`, `litmus-packages/code-organization/trait-in-scope.reject.json` |
| `mod.method.outside` | `litmus-packages/code-organization/outside-method.accept.json`, `litmus-packages/code-organization/outside-method.reject.json`, `litmus-packages/code-organization/trait-in-scope.accept.json`, `litmus-packages/code-organization/trait-in-scope.reject.json` |
| `logic.fn.opaque` | `litmus-packages/code-organization/logic-opacity.accept.json`, `litmus-packages/code-organization/logic-opacity.reject.json` |
| `mod.check` | `litmus-packages/code-organization/logic-opacity.accept.json`, `litmus-packages/code-organization/logic-opacity.reject.json`, `litmus-packages/code-organization/module-cycle.accept.json` |
| `mod.signature` | `litmus-packages/code-organization/logic-opacity.accept.json`, `litmus-packages/code-organization/logic-opacity.reject.json`, `litmus-packages/code-organization/module-cycle.accept.json` |
| `cfg.predicate` | `litmus-packages/code-organization/cfg-predicate.accept.json`, `litmus-packages/code-organization/cfg-predicate.reject.json`, `litmus-packages/code-organization/cfg-rust-grammar.accept.json`, `litmus-packages/code-organization/cfg-builtin-input.reject.json`, `litmus-packages/packaging/feature-union.accept.json`, `litmus-packages/packaging/feature-unknown-predicate.reject.json`, `litmus-packages/packaging/feature-cfg-declaration.reject.json` |
| `cfg.inputs` | `litmus-packages/code-organization/cfg-predicate.accept.json`, `litmus-packages/code-organization/cfg-predicate.reject.json`, `litmus-packages/code-organization/cfg-builtin-input.reject.json`, `litmus-packages/packaging/version-cfg.accept.json`, `litmus-packages/packaging/version-cfg.reject.json`, `litmus-packages/packaging/feature-union.accept.json`, `litmus-packages/packaging/feature-cfg-injection.reject.json`, `litmus-packages/packaging/feature-exact-cfg.reject.json`, `litmus-packages/packaging/platform-resolution-cfg.accept.json`, `litmus-packages/packaging/normal-dev-cfg-conflict.reject.json`, `litmus-packages/packaging/platform-key-cfg.reject.json` |
| `cfg.helpers` | `litmus-packages/code-organization/cfg-helpers.accept.json`, `litmus-packages/code-organization/cfg-helpers.reject.json` |
| `cfg.placement` | `litmus-packages/code-organization/cfg-placement.accept.json`, `litmus-packages/code-organization/cfg-placement.reject.json`, `litmus-packages/code-organization/cfg-unopened.accept.json`, `litmus-packages/code-organization/cfg-structural.accept.json` |
| `cfg.selection` | `litmus-packages/code-organization/cfg-selection.accept.json`, `litmus-packages/code-organization/cfg-selection.reject.json`, `litmus-packages/code-organization/cfg-unopened.accept.json`, `litmus-packages/packaging/feature-combination.reject.json`, `litmus-packages/code-organization/cfg-structural.accept.json` |
| `cfg.identity` | `litmus-packages/code-organization/cfg-cache.accept.json`, `litmus-packages/packaging/feature-cache.accept.json`, `litmus-packages/packaging/feature-context-cache.accept.json`, `litmus-packages/packaging/feature-host-context.accept.json`, `litmus-packages/packaging/own-library-test-config.accept.json`, `litmus-packages/packaging/multi-target-contexts.accept.json` |
| `test.declaration` | `litmus-packages/code-organization/test-signature.accept.json`, `litmus-packages/code-organization/test-signature.reject.json`, `litmus-packages/code-organization/wrong-result.reject.json`, `litmus-packages/code-organization/termination.accept.json`, `litmus-packages/code-organization/nested-test.reject.json` |
| `test.inclusion` | `litmus-packages/code-organization/test-inclusion.accept.json`, `litmus-packages/code-organization/test-inclusion.reject.json`, `litmus-packages/code-organization/result-normal-code.accept.json` |
| `test.result` | `litmus-packages/code-organization/test-result.accept.json`, `litmus-packages/code-organization/result-normal-code.accept.json`, `litmus-packages/code-organization/expect-failure-fact.reject.json` |
| `test.permissions` | `litmus-packages/code-organization/test-entry-needs.accept.json`, `litmus-packages/code-organization/test-entry-needs.reject.json` |
| `test.cleanup` | `litmus-packages/code-organization/test-cleanup.accept.json`, `litmus-packages/code-organization/test-cleanup.reject.json`, `litmus-packages/code-organization/linear-error.accept.json`, `litmus-packages/code-organization/linear-error.reject.json` |
| `test.isolation` | `litmus-packages/code-organization/process-isolation.accept.json`, `litmus-packages/code-organization/report-abort.accept.json`, `litmus-packages/code-organization/target-failure-scheduling.accept.json` |
| `test.integration` | `litmus-packages/code-organization/integration.accept.json`, `litmus-packages/code-organization/integration.reject.json`, `litmus-packages/packaging/feature-dev-context.accept.json`, `litmus-packages/packaging/feature-integration-context.accept.json`, `litmus-packages/packaging/feature-production-mask.reject.json`, `litmus-packages/packaging/feature-context-cache.accept.json`, `litmus-packages/packaging/own-library-tables.accept.json`, `litmus-packages/packaging/own-library-test-config.accept.json` |
| `test.selection` | `litmus-packages/code-organization/workflow.accept.json`, `litmus-packages/packaging/own-library-unit-test-exposure.accept.json` |
| `test.cache` | `litmus-packages/code-organization/workflow.accept.json`, `litmus-packages/packaging/feature-context-cache.accept.json` |
| `test.termination` | `litmus-packages/code-organization/termination.accept.json`, `litmus-packages/code-organization/wrong-result.reject.json`, `litmus-packages/code-organization/linear-error.accept.json`, `litmus-packages/code-organization/linear-error.reject.json` |
| `test.report` | `litmus-packages/code-organization/report-abort.accept.json`, `litmus-packages/code-organization/test-result.accept.json` |
| `ops.abort` | `litmus-packages/code-organization/report-abort.accept.json`, `litmus-packages/code-organization/assert-evaluation.accept.json` |
| `builtin.syntax` | `litmus-packages/code-organization/bang-namespace.accept.json`, `litmus-packages/code-organization/bang-namespace.reject.json`, `litmus-packages/code-organization/cfg-helpers.accept.json` |
| `mod.std.builtin` | `litmus-packages/code-organization/bang-namespace.accept.json`, `litmus-packages/code-organization/builtin-import.reject.json` |
| `logic.forms` | `litmus-packages/code-organization/logical-capture.accept.json`, `litmus-packages/code-organization/logical-held.accept.json`, `litmus-packages/code-organization/logical-held.reject.json` |
| `logic.capture` | `litmus-packages/code-organization/logical-capture.accept.json`, `litmus-packages/code-organization/logical-capture.reject.json` |
| `logic.prove` | `litmus-packages/code-organization/logical-prove.accept.json`, `litmus-packages/code-organization/logical-prove.reject.json` |
| `ops.assert` | `litmus-packages/code-organization/assert-library.accept.json`, `litmus-packages/code-organization/assert-library.reject.json` |
| `builtin.assert` | `litmus-packages/code-organization/assert-evaluation.accept.json`, `litmus-packages/code-organization/assert-borrow.accept.json`, `litmus-packages/code-organization/assert-borrow.reject.json`, `litmus-packages/code-organization/assert-message-escape.reject.json` |
| `text.debug` | `litmus-packages/code-organization/debug-elision.accept.json`, `litmus-packages/code-organization/debug-elision.reject.json`, `litmus-packages/code-organization/debug-proof.reject.json`, `litmus-packages/code-organization/debug-format.reject.json` |
| `mod.dependency.exposure` | `litmus-packages/dependency-visibility/private-interface.reject.json`, `litmus-packages/dependency-visibility/private-result.reject.json`, `litmus-packages/dependency-visibility/public-interface.accept.json`, `litmus-packages/dependency-visibility/public-result.accept.json`, `litmus-packages/dependency-visibility/transitive-private.reject.json`, `litmus-packages/dependency-visibility/transitive-public.accept.json`, `litmus-packages/packaging/re-export.accept.json`, `litmus-packages/packaging/re-export.reject.json`, `litmus-packages/packaging/sibling-exposure.accept.json`, `litmus-packages/packaging/sibling-exposure.reject.json`, `litmus-packages/packaging/cross-version-exposure.reject.json`, `litmus-packages/packaging/additive-shared-public.accept.json`, `litmus-packages/packaging/own-library-exposure.accept.json`, `litmus-packages/packaging/own-library-executable-exposure.accept.json`, `litmus-packages/packaging/own-library-library-exposure.reject.json`, `litmus-packages/packaging/own-library-unit-test-exposure.accept.json`, `litmus-packages/packaging/own-library-c-exposure.accept.json`, `litmus-packages/packaging/normal-dev-public-normal.accept.json`, `litmus-packages/packaging/api-hidden-pub.accept.json`, `litmus-packages/packaging/api-hidden-pub.reject.json`, `litmus-packages/packaging/api-inferred-type.accept.json`, `litmus-packages/packaging/api-inferred-type.reject.json`, `litmus-packages/packaging/api-hidden-impl.accept.json`, `litmus-packages/packaging/api-hidden-impl.reject.json`, `litmus-packages/packaging/api-hidden-contract.accept.json`, `litmus-packages/packaging/api-hidden-contract.reject.json`, `litmus-packages/packaging/platform-key-public.accept.json`, `litmus-packages/packaging/platform-key-public.reject.json` |
| `mod.dependency.identity` | `litmus-packages/dependency-visibility/distinct-identities.reject.json`, `litmus-packages/dependency-visibility/same-identity.accept.json`, `litmus-packages/packaging/re-export-consumer.accept.json`, `litmus-packages/packaging/re-export-consumer.reject.json`, `litmus-packages/packaging/coexisting-versions.accept.json`, `litmus-packages/packaging/coexisting-types.reject.json`, `litmus-packages/packaging/compatible-unification.accept.json`, `litmus-packages/packaging/cross-version-exposure.reject.json` |
| `mod.dependency.import` | `litmus-packages/dependency-visibility/direct-import.accept.json`, `litmus-packages/dependency-visibility/inferred-result.accept.json`, `litmus-packages/dependency-visibility/transitive-import.reject.json`, `litmus-packages/packaging/re-export-consumer.accept.json`, `litmus-packages/packaging/re-export-consumer.reject.json`, `litmus-packages/packaging/re-export.accept.json`, `litmus-packages/packaging/re-export.reject.json` |
| `mod.dependency.logical` | `litmus-packages/dependency-visibility/private-contract.reject.json`, `litmus-packages/dependency-visibility/private-model.reject.json`, `litmus-packages/dependency-visibility/private-proof.accept.json`, `litmus-packages/dependency-visibility/public-contract.accept.json`, `litmus-packages/dependency-visibility/public-model.accept.json`, `litmus-packages/packaging/api-hidden-contract.accept.json`, `litmus-packages/packaging/api-hidden-contract.reject.json` |
| `mod.dependency.representation` | `litmus-packages/dependency-visibility/private-abi.reject.json`, `litmus-packages/dependency-visibility/private-storage.accept.json`, `litmus-packages/dependency-visibility/public-abi.accept.json`, `litmus-packages/dependency-visibility/public-field.reject.json`, `litmus-packages/packaging/own-library-c-exposure.accept.json`, `litmus-packages/packaging/own-library-c-transitive.accept.json`, `litmus-packages/packaging/own-library-c-transitive.reject.json` |
| `mod.dependency.visibility` | `litmus-packages/dependency-visibility/default-private-result.reject.json`, `litmus-packages/dependency-visibility/default-private.accept.json`, `litmus-packages/dependency-visibility/non-boolean.reject.json`, `litmus-packages/packaging/sibling-exposure.accept.json`, `litmus-packages/packaging/sibling-exposure.reject.json`, `litmus-packages/packaging/catalogue-public.reject.json`, `litmus-packages/code-organization/catalogue-public-sibling.accept.json`, `litmus-packages/packaging/additive-shared-public.accept.json`, `litmus-packages/packaging/own-library-exposure.accept.json`, `litmus-packages/packaging/own-library-executable-exposure.accept.json`, `litmus-packages/packaging/normal-dev-public-normal.accept.json`, `litmus-packages/packaging/own-library-c-exposure.accept.json`, `litmus-packages/packaging/own-library-c-transitive.accept.json`, `litmus-packages/packaging/platform-key-public.accept.json`, `litmus-packages/packaging/platform-key-public.reject.json` |
| `pkg.cache` | `litmus-packages/packaging/cache-boundaries.accept.json`, `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/build-task.accept.json` |
| `pkg.check` | `litmus-packages/packaging/dependency-check.accept.json`, `litmus-packages/packaging/dependency-check.reject.json`, `litmus-packages/packaging/no-hooks.reject.json`, `litmus-packages/packaging/platform-resolution-bodies.accept.json`, `litmus-packages/packaging/additive-shared-check.reject.json`, `litmus-packages/packaging/own-library-unused-check.reject.json`, `litmus-packages/packaging/generated-source-check.accept.json`, `litmus-packages/packaging/generated-source-check.reject.json` |
| `pkg.compatibility` | `litmus-packages/packaging/compatibility.accept.json` |
| `pkg.crate.dependencies` | `litmus-packages/packaging/explicit-edge.accept.json`, `litmus-packages/packaging/explicit-edge.reject.json`, `litmus-packages/packaging/missing-catalogue.reject.json`, `litmus-packages/packaging/reserved-alias.reject.json`, `litmus-packages/code-organization/library-alias.accept.json`, `litmus-packages/code-organization/alias-normalization.accept.json`, `litmus-packages/code-organization/alias-normalization.reject.json`, `litmus-packages/packaging/feature-union.accept.json`, `litmus-packages/packaging/feature-unused-catalogue.accept.json`, `litmus-packages/packaging/feature-own-library-default.accept.json`, `litmus-packages/packaging/platform-explicit-edge.accept.json`, `litmus-packages/packaging/feature-optional-crate.accept.json`, `litmus-packages/packaging/feature-optional.accept.json`, `litmus-packages/packaging/feature-forward-alias.accept.json`, `litmus-packages/packaging/additive-crate-dependencies.accept.json`, `litmus-packages/packaging/additive-empty-tables.accept.json`, `litmus-packages/packaging/additive-shared-check.reject.json`, `litmus-packages/packaging/additive-shared-public.accept.json`, `litmus-packages/packaging/own-library-transitive.accept.json`, `litmus-packages/packaging/shared-local-key-distinct-aliases.accept.json`, `litmus-packages/packaging/shared-local-key-refactored.accept.json`, `litmus-packages/packaging/platform-key-crate-scope.accept.json`, `litmus-packages/packaging/platform-key-scope-overlap.accept.json`, `litmus-packages/packaging/platform-key-unselected.accept.json`, `litmus-packages/packaging/own-library-local-entry.reject.json`, `litmus-packages/packaging/own-library-self-path.reject.json`, `litmus-packages/packaging/normal-dev-crate-scope.accept.json`, `litmus-packages/packaging/workspace-inheritance.accept.json`, `litmus-packages/packaging/resolution-workspace-scope.accept.json`, `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/platform-resolution-unused.accept.json` |
| `pkg.crate.dependency-keys` | `litmus-packages/packaging/shared-local-key-distinct-aliases.accept.json`, `litmus-packages/packaging/shared-local-key-features.reject.json`, `litmus-packages/packaging/shared-local-key-identical.reject.json`, `litmus-packages/packaging/shared-local-key-optional.reject.json`, `litmus-packages/packaging/shared-local-key-refactored.accept.json`, `litmus-packages/packaging/shared-local-key-test.reject.json`, `litmus-packages/packaging/shared-local-key-unselected.reject.json`, `litmus-packages/packaging/workspace-inheritance-duplicate.reject.json` |
| `pkg.crate.own-library` | `litmus-packages/packaging/additive-crate-dependencies.accept.json`, `litmus-packages/packaging/additive-empty-tables.accept.json`, `litmus-packages/packaging/feature-own-library-default.accept.json`, `litmus-packages/packaging/own-library-absent.accept.json`, `litmus-packages/packaging/own-library-crate-item.reject.json`, `litmus-packages/packaging/own-library-exposure.accept.json`, `litmus-packages/packaging/own-library-private-item.reject.json`, `litmus-packages/packaging/own-library-tables.accept.json`, `litmus-packages/packaging/own-library-test-config.accept.json`, `litmus-packages/packaging/own-library-transitive-alias.reject.json`, `litmus-packages/packaging/own-library-transitive.accept.json`, `litmus-packages/packaging/own-library-unused-check.reject.json`, `litmus-packages/code-organization/library-alias.accept.json`, `litmus-packages/packaging/platform-key-crate-scope.accept.json`, `litmus-packages/packaging/own-library-dev-alias.reject.json`, `litmus-packages/packaging/own-library-executable-exposure.accept.json`, `litmus-packages/packaging/own-library-external-alias.reject.json`, `litmus-packages/packaging/own-library-library-exposure.reject.json`, `litmus-packages/packaging/own-library-no-self-alias.accept.json`, `litmus-packages/packaging/own-library-normalized-alias.reject.json`, `litmus-packages/packaging/own-library-optional-alias.reject.json`, `litmus-packages/packaging/own-library-platform-alias.accept.json`, `litmus-packages/packaging/own-library-renamed-external.accept.json`, `litmus-packages/packaging/own-library-unselected-alias.accept.json`, `litmus-packages/packaging/own-library-c-exposure.accept.json` |
| `pkg.crate.own-library.alias` | `litmus-packages/packaging/own-library-dev-alias.reject.json`, `litmus-packages/packaging/own-library-external-alias.reject.json`, `litmus-packages/packaging/own-library-no-self-alias.accept.json`, `litmus-packages/packaging/own-library-normalized-alias.reject.json`, `litmus-packages/packaging/own-library-optional-alias.reject.json`, `litmus-packages/packaging/own-library-platform-alias.accept.json`, `litmus-packages/packaging/own-library-renamed-external.accept.json`, `litmus-packages/packaging/own-library-unselected-alias.accept.json` |
| `pkg.dev-dependencies` | `litmus-packages/packaging/development-edge.accept.json`, `litmus-packages/packaging/development-edge.reject.json`, `litmus-packages/packaging/feature-dev-context.accept.json`, `litmus-packages/packaging/feature-integration-context.accept.json`, `litmus-packages/packaging/feature-dev-transitive.accept.json`, `litmus-packages/packaging/platform-dev.accept.json`, `litmus-packages/packaging/additive-crate-dependencies.accept.json`, `litmus-packages/packaging/platform-key-dev-active.accept.json`, `litmus-packages/packaging/platform-key-dev-inactive.accept.json`, `litmus-packages/packaging/own-library-unit-test-exposure.accept.json`, `litmus-packages/packaging/normal-dev-augmentation.accept.json`, `litmus-packages/packaging/normal-dev-source-conflict.reject.json` |
| `pkg.dev-dependencies.alias` | `litmus-packages/packaging/normal-dev-augmentation.accept.json`, `litmus-packages/packaging/normal-dev-cfg-conflict.reject.json`, `litmus-packages/packaging/normal-dev-compatible-versions.accept.json`, `litmus-packages/packaging/normal-dev-crate-scope.accept.json`, `litmus-packages/packaging/normal-dev-dev-default.accept.json`, `litmus-packages/packaging/normal-dev-different-versions.reject.json`, `litmus-packages/packaging/normal-dev-normal-default.accept.json`, `litmus-packages/packaging/normal-dev-optional-production.reject.json`, `litmus-packages/packaging/normal-dev-optional-weak.accept.json`, `litmus-packages/packaging/normal-dev-platform.accept.json`, `litmus-packages/packaging/normal-dev-production.reject.json`, `litmus-packages/packaging/normal-dev-public-normal.accept.json`, `litmus-packages/packaging/normal-dev-same-kind-overlap.accept.json`, `litmus-packages/packaging/normal-dev-source-conflict.reject.json` |
| `pkg.discovery` | `litmus-packages/packaging/authorized-domain.accept.json`, `litmus-packages/packaging/authorized-domain.reject.json` |
| `pkg.fetch` | `litmus-packages/packaging/git-path-snapshot.accept.json`, `litmus-packages/packaging/multi-package-repo.accept.json`, `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/platform-resolution-unused.accept.json` |
| `pkg.git` | `litmus-packages/packaging/exclusive-selectors.accept.json`, `litmus-packages/packaging/moved-tag.accept.json`, `litmus-packages/packaging/git-version-assertion.accept.json`, `litmus-packages/packaging/git-version-assertion.reject.json`, `litmus-packages/packaging/git-multiple-selectors.reject.json`, `litmus-packages/packaging/git-default-and-short-revision.accept.json`, `litmus-packages/packaging/git-short-ambiguous.reject.json` |
| `pkg.git.releases` | `litmus-packages/packaging/multi-package-repo.accept.json`, `litmus-packages/packaging/release-metadata.reject.json`, `litmus-packages/packaging/git-version-assertion.accept.json` |
| `pkg.identity.nominal` | `litmus-packages/dependency-visibility/same-identity.accept.json`, `litmus-packages/dependency-visibility/distinct-identities.reject.json`, `litmus-packages/packaging/coexisting-versions.accept.json`, `litmus-packages/packaging/coexisting-types.reject.json`, `litmus-packages/packaging/compatible-unification.accept.json`, `litmus-packages/packaging/git-default-and-short-revision.accept.json`, `litmus-packages/packaging/git-same-version-snapshots.accept.json`, `litmus-packages/packaging/git-same-version-snapshots.reject.json` |
| `pkg.identity` | `litmus-packages/packaging/identity-mismatch.reject.json`, `litmus-packages/packaging/multi-package-repo.accept.json` |
| `pkg.identity.declaration` | `litmus-packages/packaging/authorized-domain.accept.json`, `litmus-packages/packaging/authorized-domain.reject.json`, `litmus-packages/packaging/identity-mismatch.reject.json`, `litmus-packages/packaging/patch-git-candidate.accept.json` |
| `pkg.import` | `litmus-packages/packaging/explicit-edge.accept.json`, `litmus-packages/packaging/explicit-edge.reject.json`, `litmus-packages/code-organization/library-alias.accept.json`, `litmus-packages/code-organization/alias-normalization.accept.json`, `litmus-packages/packaging/additive-crate-dependencies.accept.json`, `litmus-packages/packaging/additive-empty-tables.accept.json`, `litmus-packages/packaging/own-library-tables.accept.json`, `litmus-packages/packaging/own-library-transitive-alias.reject.json`, `litmus-packages/packaging/own-library-transitive.accept.json` |
| `pkg.lock` | `litmus-packages/packaging/lock-modes.accept.json`, `litmus-packages/packaging/moved-tag.accept.json`, `litmus-packages/packaging/coexisting-versions.accept.json`, `litmus-packages/packaging/feature-cache.accept.json`, `litmus-packages/packaging/feature-candidate.accept.json`, `litmus-packages/packaging/platform-resolution-lock.accept.json`, `litmus-packages/packaging/root-discovery-dependency-context.accept.json`, `litmus-packages/packaging/root-discovery-nested-root.accept.json`, `litmus-packages/packaging/workspace-root.accept.json`, `litmus-packages/packaging/resolution-workspace-scope.accept.json`, `litmus-packages/packaging/resolution-workspace-scope.reject.json`, `litmus-packages/packaging/resolution-lock-contexts.accept.json`, `litmus-packages/packaging/resolution-inactive-cfg.accept.json` |
| `pkg.lock.locked` | `litmus-packages/packaging/lock-modes.accept.json`, `litmus-packages/packaging/platform-resolution-lock.accept.json`, `litmus-packages/packaging/resolution-lock-contexts.accept.json`, `litmus-packages/packaging/patch-candidate-constraints.accept.json` |
| `pkg.lock.offline` | `litmus-packages/packaging/lock-modes.accept.json`, `litmus-packages/packaging/platform-resolution-offline.accept.json` |
| `pkg.manifest` | `litmus-packages/packaging/manifest-version.accept.json`, `litmus-packages/packaging/manifest-version.reject.json`, `litmus-packages/packaging/no-hooks.reject.json`, `litmus-packages/packaging/unknown-key.accept.json`, `litmus-packages/code-organization/target-kinds.accept.json`, `litmus-packages/code-organization/alias-normalization.accept.json`, `litmus-packages/code-organization/alias-normalization.reject.json`, `litmus-packages/code-organization/manifest-metadata.accept.json`, `litmus-packages/code-organization/manifest-root-metadata.accept.json`, `litmus-packages/packaging/package-semver.accept.json`, `litmus-packages/packaging/package-semver.reject.json`, `litmus-packages/packaging/manifest-conventions.accept.json`, `litmus-packages/packaging/manifest-metadata-type.reject.json`, `litmus-packages/packaging/retired-forced-override.reject.json` |
| `pkg.override` | `litmus-packages/packaging/root-override.accept.json`, `litmus-packages/packaging/root-override.reject.json`, `litmus-packages/packaging/root-discovery-override-owner.accept.json`, `litmus-packages/packaging/patch-candidate-constraints.accept.json`, `litmus-packages/packaging/patch-candidate-constraints.reject.json`, `litmus-packages/packaging/patch-preserves-snapshot.accept.json`, `litmus-packages/packaging/retired-forced-override.reject.json`, `litmus-packages/packaging/patch-git-candidate.accept.json` |
| `pkg.path` | `litmus-packages/packaging/git-path-snapshot.accept.json`, `litmus-packages/packaging/relative-path.accept.json`, `litmus-packages/packaging/remote-path-escape.reject.json`, `litmus-packages/packaging/workspace-inheritance.accept.json` |
| `pkg.resolve` | `litmus-packages/packaging/exact-diamond.accept.json`, `litmus-packages/packaging/exact-diamond.reject.json`, `litmus-packages/packaging/multi-package-repo.accept.json`, `litmus-packages/packaging/coexisting-versions.accept.json`, `litmus-packages/packaging/compatible-unification.accept.json`, `litmus-packages/packaging/version-cfg.accept.json`, `litmus-packages/packaging/version-cfg.reject.json`, `litmus-packages/packaging/exact-revisions.accept.json`, `litmus-packages/packaging/compatible-exact-pins.reject.json`, `litmus-packages/packaging/zero-minor-conflict.reject.json`, `litmus-packages/packaging/zero-minor-coexist.accept.json`, `litmus-packages/packaging/zero-patch-coexist.accept.json`, `litmus-packages/packaging/prerelease-line-conflict.reject.json`, `litmus-packages/packaging/compatible-exact-pins.accept.json`, `litmus-packages/packaging/compatible-line-alternative.accept.json`, `litmus-packages/packaging/feature-union.accept.json`, `litmus-packages/packaging/feature-unknown-request.reject.json`, `litmus-packages/packaging/feature-candidate.accept.json`, `litmus-packages/packaging/platform-resolution.accept.json`, `litmus-packages/packaging/platform-resolution-conflict.reject.json`, `litmus-packages/packaging/platform-resolution-feature.accept.json`, `litmus-packages/packaging/platform-resolution-cfg.accept.json`, `litmus-packages/packaging/platform-key-version-conflict.reject.json`, `litmus-packages/packaging/platform-key-version-select.accept.json`, `litmus-packages/packaging/normal-dev-compatible-versions.accept.json`, `litmus-packages/packaging/normal-dev-different-versions.reject.json`, `litmus-packages/packaging/git-same-version-snapshots.accept.json`, `litmus-packages/packaging/patch-candidate-constraints.reject.json`, `litmus-packages/packaging/git-release-ambiguity.reject.json` |
| `pkg.resolve.platforms` | `litmus-packages/packaging/platform-resolution-bodies.accept.json`, `litmus-packages/packaging/platform-resolution-cfg.accept.json`, `litmus-packages/packaging/platform-resolution-conflict.reject.json`, `litmus-packages/packaging/platform-resolution-false.reject.json`, `litmus-packages/packaging/platform-resolution-feature.accept.json`, `litmus-packages/packaging/platform-resolution-lock.accept.json`, `litmus-packages/packaging/platform-resolution-offline.accept.json`, `litmus-packages/packaging/platform-resolution.accept.json`, `litmus-packages/packaging/feature-optional-platform.accept.json`, `litmus-packages/packaging/platform-key-resolution-only.accept.json`, `litmus-packages/packaging/platform-key-version-conflict.reject.json`, `litmus-packages/packaging/platform-key-version-select.accept.json`, `litmus-packages/packaging/resolution-workspace-scope.accept.json` |
| `pkg.root` | `litmus-packages/packaging/root-selection.accept.json`, `litmus-packages/packaging/workspace-root.accept.json`, `litmus-packages/packaging/root-discovery-dependency-context.accept.json`, `litmus-packages/packaging/root-discovery-nested-root.accept.json`, `litmus-packages/packaging/root-discovery-invalid-nearest.accept.json`, `litmus-packages/packaging/root-discovery-virtual-edit.accept.json`, `litmus-packages/packaging/root-discovery-explicit.accept.json`, `litmus-packages/packaging/root-discovery-missing.accept.json` |
| `pkg.source` | `litmus-packages/packaging/nested-source.accept.json`, `litmus-packages/packaging/nested-source.reject.json`, `litmus-packages/code-organization/module-path-boundary.reject.json`, `litmus-packages/packaging/generated-source-check.accept.json`, `litmus-packages/packaging/generated-source-check.reject.json` |
| `pkg.target` | `litmus-packages/packaging/binary-dependency.accept.json`, `litmus-packages/packaging/binary-dependency.reject.json`, `litmus-packages/packaging/one-library.accept.json`, `litmus-packages/packaging/one-library.reject.json`, `litmus-packages/code-organization/target-kinds.accept.json`, `litmus-packages/code-organization/target-kinds.reject.json`, `litmus-packages/code-organization/library-alias.accept.json`, `litmus-packages/code-organization/target-discovery.accept.json`, `litmus-packages/code-organization/renamed-target.accept.json`, `litmus-packages/code-organization/target-name.reject.json`, `litmus-packages/packaging/own-library-absent.accept.json` |
| `pkg.version` | `litmus-packages/packaging/stable-range.accept.json`, `litmus-packages/packaging/stable-range.reject.json`, `litmus-packages/packaging/zero-major-range.accept.json`, `litmus-packages/packaging/requirement-syntax.reject.json`, `litmus-packages/packaging/prerelease-opt-in.accept.json`, `litmus-packages/packaging/prerelease-opt-in.reject.json`, `litmus-packages/packaging/package-semver.accept.json`, `litmus-packages/packaging/package-semver.reject.json`, `litmus-packages/packaging/requirement-matching.accept.json`, `litmus-packages/packaging/platform-resolution-bodies.accept.json` |
| `pkg.workspace` | `litmus-packages/packaging/workspace-members.accept.json`, `litmus-packages/packaging/workspace-members.reject.json`, `litmus-packages/packaging/workspace-root.accept.json`, `litmus-packages/packaging/workspace-discovery.accept.json`, `litmus-packages/packaging/workspace-discovery.reject.json`, `litmus-packages/packaging/workspace-locator.accept.json` |
| `pkg.workspace.root` | `litmus-packages/packaging/root-discovery-nonmember.reject.json`, `litmus-packages/packaging/root-discovery-dependency-context.accept.json`, `litmus-packages/packaging/root-discovery-nested-root.accept.json`, `litmus-packages/packaging/root-discovery-override-owner.accept.json`, `litmus-packages/packaging/root-discovery-explicit.accept.json`, `litmus-packages/packaging/workspace-root.accept.json`, `litmus-packages/packaging/workspace-locator.accept.json`, `litmus-packages/packaging/workspace-locator.reject.json` |

| `mod.use.forms` | `litmus-packages/code-organization/use-tree.accept.json`, `litmus-packages/code-organization/use-tree.reject.json`, `litmus-packages/code-organization/glob-imports.accept.json` |

| `values.modes.call-site` | `litmus-packages/code-organization/method-collision.accept.json`, `litmus-packages/code-organization/qualified-receiver-mode.reject.json` |
| `mod.method.clash` | `litmus-packages/code-organization/method-collision.accept.json`, `litmus-packages/code-organization/method-collision.reject.json`, `litmus-packages/code-organization/inherent-priority.accept.json`, `litmus-packages/code-organization/inherent-duplicate.reject.json`, `litmus-packages/code-organization/qualified-receiver-mode.reject.json` |

| `cfg.features` | `litmus-packages/packaging/feature-union.accept.json`, `litmus-packages/packaging/feature-empty-request.accept.json`, `litmus-packages/packaging/feature-unknown-request.reject.json`, `litmus-packages/packaging/feature-unknown-predicate.reject.json`, `litmus-packages/packaging/feature-cfg-injection.reject.json`, `litmus-packages/packaging/feature-cfg-declaration.reject.json`, `litmus-packages/packaging/feature-exact-cfg.reject.json`, `litmus-packages/packaging/feature-combination.reject.json`, `litmus-packages/packaging/feature-cache.accept.json`, `litmus-packages/packaging/feature-unused-catalogue.accept.json`, `litmus-packages/packaging/feature-candidate.accept.json`, `litmus-packages/packaging/feature-default.accept.json`, `litmus-packages/packaging/feature-default-not-veto.accept.json`, `litmus-packages/packaging/feature-group-transitive.accept.json`, `litmus-packages/packaging/feature-default-absent.reject.json`, `litmus-packages/packaging/platform-feature-requests.accept.json`, `litmus-packages/packaging/platform-resolution-feature.accept.json`, `litmus-packages/packaging/feature-optional-hidden-name.reject.json`, `litmus-packages/packaging/feature-optional-implicit.accept.json`, `litmus-packages/packaging/feature-optional-suppressed.accept.json`, `litmus-packages/packaging/feature-optional.accept.json`, `litmus-packages/packaging/feature-forward-unknown-feature.reject.json`, `litmus-packages/packaging/feature-forward-weak-union.accept.json`, `litmus-packages/packaging/shared-local-key-distinct-aliases.accept.json`, `litmus-packages/packaging/shared-local-key-refactored.accept.json` |

| `cfg.feature-defaults` | `litmus-packages/packaging/feature-default.accept.json`, `litmus-packages/packaging/feature-default-opt-out.accept.json`, `litmus-packages/packaging/feature-default-not-veto.accept.json`, `litmus-packages/packaging/feature-default-explicit.accept.json`, `litmus-packages/packaging/feature-default-boolean.reject.json`, `litmus-packages/packaging/feature-default-absent.accept.json`, `litmus-packages/packaging/feature-default-absent.reject.json`, `litmus-packages/packaging/feature-root-cli.accept.json`, `litmus-packages/packaging/workspace-root-features.accept.json`, `litmus-packages/packaging/workspace-root-features.reject.json`, `litmus-packages/packaging/feature-root-unknown.accept.json`, `litmus-packages/packaging/feature-own-library-default.accept.json`, `litmus-packages/packaging/feature-inactive-context.accept.json`, `litmus-packages/packaging/feature-optional.accept.json`, `litmus-packages/packaging/feature-forward-weak.accept.json`, `litmus-packages/packaging/normal-dev-dev-default.accept.json`, `litmus-packages/packaging/normal-dev-normal-default.accept.json`, `litmus-packages/packaging/workspace-root.accept.json` |

| `cfg.feature-groups` | `litmus-packages/packaging/feature-default.accept.json`, `litmus-packages/packaging/feature-default-opt-out.accept.json`, `litmus-packages/packaging/feature-group-transitive.accept.json`, `litmus-packages/packaging/feature-group-cycle.accept.json`, `litmus-packages/packaging/feature-group-self.reject.json`, `litmus-packages/packaging/feature-group-unknown.reject.json`, `litmus-packages/packaging/feature-root-cli.accept.json`, `litmus-packages/packaging/feature-optional-explicit-name.accept.json`, `litmus-packages/packaging/feature-optional-implicit.accept.json` |
| `cfg.feature-forwarding` | `litmus-packages/packaging/feature-optional-crate.accept.json`, `litmus-packages/packaging/feature-optional-explicit-name.accept.json`, `litmus-packages/packaging/feature-optional-hidden-name.reject.json`, `litmus-packages/packaging/feature-optional-implicit.accept.json`, `litmus-packages/packaging/feature-optional-platform.accept.json`, `litmus-packages/packaging/feature-optional-shadow.reject.json`, `litmus-packages/packaging/feature-optional-suppressed.accept.json`, `litmus-packages/packaging/feature-optional.accept.json`, `litmus-packages/packaging/feature-forward-alias.accept.json`, `litmus-packages/packaging/feature-forward-dev.accept.json`, `litmus-packages/packaging/feature-forward-missing.reject.json`, `litmus-packages/packaging/feature-forward-nested.reject.json`, `litmus-packages/packaging/feature-forward-nonoptional.reject.json`, `litmus-packages/packaging/feature-forward-unknown-feature.reject.json`, `litmus-packages/packaging/feature-forward-weak-nonoptional.reject.json`, `litmus-packages/packaging/feature-forward-weak-other-caller.accept.json`, `litmus-packages/packaging/feature-forward-weak-union.accept.json`, `litmus-packages/packaging/feature-forward-weak.accept.json`, `litmus-packages/packaging/normal-dev-optional-production.reject.json`, `litmus-packages/packaging/normal-dev-optional-weak.accept.json`, `litmus-packages/packaging/resolution-feature-availability.reject.json` |
| `pkg.optional-dependencies` | `litmus-packages/packaging/feature-optional-boolean.reject.json`, `litmus-packages/packaging/feature-optional-crate.accept.json`, `litmus-packages/packaging/feature-optional-dev.reject.json`, `litmus-packages/packaging/feature-optional-inactive-alias.reject.json`, `litmus-packages/packaging/feature-optional-platform.accept.json`, `litmus-packages/packaging/feature-optional.accept.json`, `litmus-packages/packaging/feature-forward-dev.accept.json`, `litmus-packages/packaging/feature-forward-weak.accept.json`, `litmus-packages/packaging/platform-key-disabled-optional.accept.json`, `litmus-packages/packaging/normal-dev-optional-production.reject.json`, `litmus-packages/packaging/normal-dev-optional-weak.accept.json` |

| `cfg.feature-contexts` | `litmus-packages/packaging/feature-dev-context.accept.json`, `litmus-packages/packaging/feature-production-mask.reject.json`, `litmus-packages/packaging/feature-integration-context.accept.json`, `litmus-packages/packaging/feature-dev-transitive.accept.json`, `litmus-packages/packaging/feature-context-cache.accept.json`, `litmus-packages/packaging/feature-host-context.accept.json`, `litmus-packages/packaging/feature-inactive-context.accept.json`, `litmus-packages/packaging/platform-dev.accept.json`, `litmus-packages/packaging/platform-feature-requests.accept.json`, `litmus-packages/packaging/platform-resolution-feature.accept.json`, `litmus-packages/packaging/feature-forward-dev.accept.json`, `litmus-packages/packaging/feature-forward-weak-other-caller.accept.json`, `litmus-packages/packaging/feature-forward-weak-union.accept.json`, `litmus-packages/packaging/shared-local-key-refactored.accept.json`, `litmus-packages/packaging/normal-dev-augmentation.accept.json`, `litmus-packages/packaging/normal-dev-crate-scope.accept.json`, `litmus-packages/packaging/normal-dev-optional-weak.accept.json`, `litmus-packages/packaging/normal-dev-platform.accept.json`, `litmus-packages/packaging/normal-dev-production.reject.json`, `litmus-packages/packaging/multi-target-contexts.accept.json` |

| `pkg.target-predicate` | `litmus-packages/packaging/platform-selection.accept.json`, `litmus-packages/packaging/platform-selectors.accept.json`, `litmus-packages/packaging/platform-predicate-custom.reject.json`, `litmus-packages/packaging/platform-predicate-feature.reject.json`, `litmus-packages/packaging/platform-predicate-test.reject.json`, `litmus-packages/packaging/platform-predicate-unknown.reject.json` |

| `pkg.target-dependencies` | `litmus-packages/packaging/platform-selection.accept.json`, `litmus-packages/packaging/platform-inactive-alias.reject.json`, `litmus-packages/packaging/platform-selectors.accept.json`, `litmus-packages/packaging/platform-explicit-edge.accept.json`, `litmus-packages/packaging/platform-dev.accept.json`, `litmus-packages/packaging/platform-feature-requests.accept.json`, `litmus-packages/packaging/platform-resolution.accept.json`, `litmus-packages/packaging/feature-optional-platform.accept.json`, `litmus-packages/packaging/platform-key-complementary.accept.json`, `litmus-packages/packaging/platform-key-crate-scope.accept.json`, `litmus-packages/packaging/platform-key-elsewhere.accept.json`, `litmus-packages/packaging/platform-key-exact-overlap.accept.json`, `litmus-packages/packaging/platform-key-identical.accept.json`, `litmus-packages/packaging/platform-key-unconditional.accept.json`, `litmus-packages/packaging/normal-dev-platform.accept.json`, `litmus-packages/packaging/dependency-source-family.accept.json`, `litmus-packages/packaging/dependency-source-family.reject.json` |
| `pkg.target-dependencies.unique` | `litmus-packages/packaging/platform-key-complementary.accept.json`, `litmus-packages/packaging/platform-key-crate-scope.accept.json`, `litmus-packages/packaging/platform-key-dev-active.accept.json`, `litmus-packages/packaging/platform-key-dev-inactive.accept.json`, `litmus-packages/packaging/platform-key-disabled-optional.accept.json`, `litmus-packages/packaging/platform-key-elsewhere.accept.json`, `litmus-packages/packaging/platform-key-exact-overlap.accept.json`, `litmus-packages/packaging/platform-key-identical.accept.json`, `litmus-packages/packaging/platform-key-resolution-only.accept.json`, `litmus-packages/packaging/platform-key-scope-overlap.accept.json`, `litmus-packages/packaging/platform-key-unconditional.accept.json`, `litmus-packages/packaging/platform-key-unselected.accept.json`, `litmus-packages/packaging/platform-key-version-conflict.reject.json`, `litmus-packages/packaging/platform-key-version-select.accept.json`, `litmus-packages/packaging/normal-dev-same-kind-overlap.accept.json`, `litmus-packages/packaging/platform-key-public.accept.json`, `litmus-packages/packaging/platform-key-public.reject.json`, `litmus-packages/packaging/platform-key-cfg.reject.json` |

The packaging root/fetch/lock/cache scenarios describe observable operations,
not fabricated source-rejection verdicts. pkg.root, pkg.fetch, pkg.lock and its
mode rules, pkg.cache and pkg.compatibility therefore use acceptance scenarios
with explicit forbidden observations. The future runner must demonstrate those
negative observations fail; no semantic execution is claimed here. Source and
manifest admission boundaries have ordinary accept/reject fixtures.

The host/platform context cases supply synthetic resolved role/edge inputs to a
future resolver-unit-test harness. Their context-input.json is fixture data, not
manifest syntax or a build hook. They specify the feature-boundary contract before
the source mechanisms are supplied. P04a now adds platform tables with concrete
fixtures; task entry/output/enforcement protocols remain explicit follow-ups. P04b separately specifies off-platform
resolution and lock participation, with nine concrete fixtures; the earlier
synthetic cases exercise only the build-feature boundary. P11 now supplies the
broader root scope under pkg.resolve.scope.

P06a intentionally migrates earlier RFC 0006 paper fixtures from replacement
and catalogue-reference semantics to shared plus additive requirements. CLI-only
and unused-feature cases move requirements into their owning crate's tables;
shared-edge cases now survive empty crate tables. The historical filenames
missing-catalogue.reject and catalogue-public.reject are retained, but now reject
the obsolete indirection and a non-Boolean shared public field respectively. The
owner's additive decision supersedes their earlier proposed boundaries. No fixture
from another RFC or established implementation is reinterpreted by this migration.
The earlier Cargo probe tested the graph adapter against the then-current draft;
its empty-table result is historical evidence, not the current Proverb policy.

The final build/native cases use synthetic executor and selected-link inputs, not
invented task or provider manifest syntax. A future runner must supply the declared
toolchain and enforcement capabilities, then reject undeclared accesses, unavailable
enforcement, output escapes, invalid generated source and competing link providers.
The multi-target case is operational: feature/context observations must fail if
requests leak across targets or host contexts. pkg.cache and cfg.target-contexts
therefore have forbidden-reuse observations instead of artificial source rejections.

The fixtures are design cases. In particular cfg/cache, harness isolation and
selection cases include `scenario.txt` observations for a future runner; they
are accepted source programs even when a test execution is expected to fail.
This also applies to test.report and ops.abort: report-abort and assertion
scenarios require actual execution/fault injection. test.result supplies failure
values rather than a new rejection rule; test.cleanup provides the early-return
rejection boundary. For those operational rules a fabricated compile-time rejection would test the
wrong boundary. They intentionally have acceptance scenarios and explicit
negative runtime/cache observations rather than reject-source pairs. Every
other missing-pair warning must be resolved or explained before acceptance.

The companion Scope PR extends this table with the precise scope/core changes;
there is no scope rule change in this PR alone.

## Interactions

| Area | Effect |
|---|---|
| Types and traits | Nominal identities survive re-exports; ordered local-type ownership, indexed implementations and traits in scope; Termination/IntoTestFailure are nominal checked protocols; TestResult remains an alias |
| Contracts, logic and proofs | Selected config only; no test exemptions; logical opening follows RFC 0008 authority; explicit proof-body dependencies recorded |
| Ownership and permissions | ? follows ordinary cleanup; entry roots follow accepted policy; Scope::Needs borrows are call-scoped in the companion change |
| Erasure/runtime | Inactive declarations absent from core; tests ordinary code with private generated dispatch; return values converted to owned reports; fatal assertions abort |
| Modules/compilation/cache | Module signatures and item artifacts; cycles resolved through declarations; explicit cfg/index fingerprints |
| C interop | Source pub/re-exports do not create C exports; cfg selects extern declarations as whole entities; foreign publication rules persist |
| Diagnostics | Show defining and use modules, inaccessible segment, cfg reason, test identity, missing cleanup permission; no unsupported diagnostic counts as a passing case |
| Trust/Lean | No new trust added by this proposal; audit always-enabled diagnostic adapter on acceptance; checked wrappers add no proof axiom; model resolver/privacy/coherence before compiler builds |

## Alternatives

- Keep directory modules and file privacy: cheap discovery, but file movement
  changes access and grouped child tests do not naturally match privacy.
- Adopt source organization but compile whole crates: unnecessary coupling and
  contrary to the existing performance decisions.
- Keep external dependencies package-wide only: closest to Cargo, but CLI-only
  requirements also enter library builds unless separated by features or packages.
  P06a retains shared defaults and adds crate-local requirements for narrower scope.
- Make crate tables replace inherited dependencies: permits individual exclusions,
  but adding an empty or partial table removes existing edges. P06a chooses union
  without subtraction; move a requirement to the crates that actually need it.
- Merge a shared and crate-local entry with the same key: avoids moving shared
  requirements, but needs source/version, feature/default, optionality, cfg and
  visibility composition rules. P06c1 instead rejects repetition and permits
  independent entries in the crates that need them. This does not change graph
  feature union after those entries resolve.
- Require complementary platform entries: simplifies one dependency edge but
  duplicates the base declaration to add a platform feature. Active composition
  follows Cargo and checks Proverb-specific exact cfg and public authorization.
- Allow a matching local-crate declaration to configure the generated library
  edge: would let an executable explicitly authorize public exposure, but P06c3
  removes that executable-only requirement and its configuration syntax. Retaining
  private-dependency checks on every executable pub declaration would add work
  without describing an importable library API. Item privacy remains enforced.
- Forbid the same key in normal and development dependencies: gives uniform alias
  uniqueness, but tests need another name for the same instance. That extra alias
  still shares its feature union. P07 permits compatible test-only augmentation,
  preserving a single instance per selected alias and separate production validation.
- Require exact-directory manifest lookup and member-local resolution roots:
  avoids ancestor discovery, but changes the lock/cache context depending on how
  the same workspace member is invoked. P08 adopts nearest-manifest discovery and
  an owning workspace context, with an explicit manifest-path escape from cwd
  dependence. Explicit paths do not detach members from their workspaces.
- Keep only canonical public paths: simpler alias resolution, but public API
  structure forces implementation layout. Explicit re-exports bound the work.
- Limit cfg to whole items: simpler placement but duplicates types and impls.
  Structural selection produces a complete program before checking while contract
  clauses remain attached to their function.
- Check every cfg combination: stronger claim, exponential/config-dependent work;
  not the selected-program contract the owner chose.
- Threads or recycled worker processes: lower startup cost, but abort containment
  or clean process state is lost. Keep as a measured opt-in future proposal.
- TestResult-only returns or a raw exit-code protocol: simpler harness entry, but
  excludes unit/custom return types or loses structured diagnostics. A consuming
  report protocol keeps extensibility without silently disposing of linear errors.
- Ordinary functions for every built-in: hides non-moving capture and lazy messages;
  fixed bang forms make those semantics explicit without a general macro engine.
- Mandatory Test context and soft expectations: useful for injected services or
  collecting failures, but not required for discovery or ordinary early-return
  assertions. Library helpers can supply explicit aggregation later.

## Prior art

[Rust modules](https://doc.rust-lang.org/reference/items/modules.html) and
[privacy](https://doc.rust-lang.org/reference/visibility-and-privacy.html) supply
the source forms, descendant access and explicit re-exports. Its
[package/crate distinction](https://doc.rust-lang.org/book/ch07-01-packages-and-crates.html)
is retained. Its crate invocation boundary is not a requirement of that syntax;
[rustc queries](https://rustc-dev-guide.rust-lang.org/query.html) already cache
finer computations. Proverb explicitly requires module signatures/item reuse.
P06a retains Cargo's shared package requirements but adds lib/bin/test-local
dependency tables, including their platform-qualified forms. Cargo does not
provide these crate-local tables. This deliberate extension limits selected build
graphs without requiring a new package for every binary-specific dependency.
Platform dependency composition follows Cargo's active feature/default requests.
Proverb additionally checks exact cfg and public authorization. Cargo reference
cases combined matching platform and unconditional features, and rejected
disjoint entries using different local sources. Source families here follow
P16/P17 and the same resolved-instance constraint.

P06c3 follows Cargo's automatic access to the package library without an explicit
own-library entry. Offline Cargo 1.100.1 checks accepted a binary returning an
own-library type and a renamed external dependency; a used colliding external
alias produced E0464, while a normal path dependency on the package itself
produced a cycle error. Proverb specifies an earlier manifest/graph collision
error, including unused aliases. Cargo's experimental public-dependency machinery
passes private-dependency annotations for library targets; ordinary executable
pub declarations do not need the explicit override previously proposed here.
These observations motivated removing that override and the executable exposure
check. They are Cargo evidence, not Proverb implementation results.

P07 follows Cargo's common normal/dev same-key augmentation. Offline Cargo 1.100.1
checks accepted normal and test builds; removing the test-only feature request
made test compilation fail, while a different local dev source was a manifest
error. A second probe confirmed weak forwarding through an active dev entry while
its optional normal entry and normal-only base feature stayed disabled. Activating
the normal entry separately added base. The ordinary production graph had no alias;
moving a test-only call into a production body failed. These are Cargo reference
observations; broader Cargo version/source corner cases are not inferred from them.

P08 follows Cargo's package/workspace distinction during command discovery. An
offline Cargo 1.100.1 probe from a member's src directory found the member manifest,
identified the parent workspace separately, and checked only that member. The
workspace owned the lock and target directory, including when an explicit member
manifest path was supplied. This establishes the basic comparison; the Proverb
paper cases specify failed lookup, editing and ownership boundaries without
claiming they have been executed.

The routine batch follows [Cargo workspaces](https://doc.rust-lang.org/cargo/reference/workspaces.html)
and [Rust imports](https://doc.rust-lang.org/reference/items/use-declarations.html).
Offline Cargo 1.100.1 probes confirmed glob/exclusion membership, an automatic path
member, root default selection, standalone invocation of an excluded package, and
member overrides of inherited default-features with additive explicit features.
The last behavior follows Cargo's current edition-2024 rule, not older editions'
restriction. Rustc probes confirmed explicit-path child placement, visibility
filtering by public globs, acceptance of unused glob ambiguity, and empty glob
cycles. These reference checks do not execute Proverb's paper examples. Source
containment, exact cfg, per-crate tables and proof-aware boundaries remain explicit
Proverb rules. Unrequested Rust fields such as edition/rust-version, output kinds,
archive selection and registry publication allowlists are deferred, not silently
supported by warning about an unknown key.

[Cargo version requirements](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html#version-requirement-syntax)
and the [semver matcher](https://docs.rs/semver/1.0.28/semver/struct.VersionReq.html)
supply P02's syntax and eligibility semantics. This adopts neither a central
registry nor every Cargo resolver policy. The owner separately chose mandatory
compatible-line unification in P02b, following
[Cargo’s compatibility rule](https://doc.rust-lang.org/cargo/reference/resolver.html#semver-compatibility).

[Rust cfg](https://doc.rust-lang.org/reference/conditional-compilation.html) is
the predicate syntax precedent. P03 separately adopts additive requests using
the [Cargo feature model](https://doc.rust-lang.org/cargo/reference/features.html);
defaults/local groups follow P03a. P03b follows
[Cargo's modern feature-union boundaries](https://doc.rust-lang.org/cargo/reference/resolver.html#feature-resolver-version-2)
and adds independent production validation to the default test command.
P05 follows Cargo's optional dependencies, namespaced activation and strong/weak
forwarding forms, including implicit-feature suppression. P04a borrows
[Cargo platform tables](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html#platform-specific-dependencies),
with an explicit platform-facts-only predicate restriction and hard diagnostics.
P04b follows [Cargo's platform-independent version resolution](https://doc.rust-lang.org/cargo/reference/resolver.html#dependency-kinds).
Compilation and modern build-feature resolution still filter platform edges.
P11 subsequently adopts broad workspace/all-root-feature lock resolution while
keeping Proverb's exact cfg and selected build projections separate.
[Rust test attributes](https://doc.rust-lang.org/reference/attributes/testing.html)
already permit result-returning tests; this is not a novel error-propagation trick.
[Zig tests](https://ziglang.org/documentation/master/#Zig-Test) likewise use ordinary
fallible control flow. [Go testing](https://pkg.go.dev/testing) provides integrated
selection and benchmarks but uses testing context methods and test-specific file
organization. [pytest assertions](https://docs.pytest.org/en/stable/how-to/assert.html)
show the value of detailed operand/location diagnostics; Proverb proposes checked
library values plus fixed assertion wrappers that capture expressions and locations.
[Swift Testing](https://developer.apple.com/documentation/testing) and
[Kotlin tests](https://kotlinlang.org/api/core/kotlin-test/) illustrate annotation
metadata and explicit test discovery across tooling. None determines Proverb's
process isolation or linear cleanup rules.

## Unresolved questions

The [audit queue](../../issues/code-organization-audit.md) is closed after the
owner approved the final P19/P24 bundle, primarily for reliable fine-grained cache
reuse and independent outputs. All 33 recorded rows are decided, aligned, preserved
or explicitly assigned to implementation prerequisites; no policy approval round
remains. The owner recorded acceptance in [code-organization](../../issues/code-organization.md). Protocol/platform follow-ups in package-formats block implementation
of those facilities; accepting this RFC will not invent their encodings.

An owner-authorized standalone Cargo reuse probe is recorded in the
[audit investigation](../../issues/code-organization-audit.md#cargo-implementation-reuse-investigation).
It successfully fed Git-derived package summaries to Cargo's version resolver,
including selected library edges and version/feature constraints. It does not
establish complete manifest, modern feature-context, lock or source integration.
Cargo's large library dependency surface and unstable internal API remain costs;
a pinned adapter or extraction must be evaluated before choosing an implementation.
This evidence does not establish an implementation choice or change the module/item
compilation plan. The spike is outside this design change; no production code
depends on it.

The [implementation task](../../issues/code-organization-build.md) records
the reference, compiler, package, testing and cache slices plus the decision
and protocol dependencies. It tracks the build as one PR with reviewable commits.

Existing historical fixtures are not quietly reinterpreted by adding these new
ones. An implementation PR must list the old file-private/implicit-directory
expectations it migrates and preserve rejection reasons that still apply.
No compiler/model/library implementation, harness execution or compile-speed
measurement is included here. Validation results and fresh adversarial review
will be recorded in the PR; artifact checks alone do not validate semantics.


### Adversarial review

A fresh read-only reviewer examined the draft and affected rules. The review
found three fixture problems: tests were not explicitly selected in test mode,
the process scenario did not detect successful-worker reuse, and the re-export
rejection failed access before reaching visibility widening. The revised cases
select unit/integration modes explicitly, count actual child creation for two
successful tests, and re-export a crate-visible item publicly. These are paper
boundary corrections, not new execution claims. Repository checks are recorded
in the PR alongside the pending parser/harness limitations.


A second fresh read-only review covered the test-return and built-in refinement.
It found a Held fixture that abandoned its linear result, an assertion message
that could return out of a failed assertion, and a disabled-debug scenario that
did not detect skipping format checking. The fixtures now transfer Held, the
message rule rejects outward control transfers, and a missing-Display case must
reject with debug enabled or disabled. Additional cases exercise a linear Result
success payload and detect reversed/duplicated equality-operand evaluation.
The reviewer verified the three corrections and found no remaining semantic
blocker in that refinement. These remain paper boundaries, not executed semantics.


A third fresh read-only review covered packaging, manifests, independent Git
selections and the folded visibility rules. It found otherwise-unsatisfiable
inputs in two rejection scenarios, a cache scenario without a dependent client,
and a reserved-alias citation pointing at the wrong rule. The scenarios now
provide matching release/outside-source inputs, app calls the dependency whose
signature is mutated, and the alias case cites the reservation rule. The reviewer
verified those fixes and found no remaining blocker in this consolidation.
Concrete fixture manifests and RFC TOML blocks were syntax-audited separately;
no package resolution, fetching, semantic verdict or cache behavior was executed.

A fourth fresh read-only review covered the local Rust-audit alignment. The
revision isolates trait lookup fixtures from dependency exposure, preserves
exportability checks on block-local pub use, and suppresses duplicate inferred
targets when a conventional source has an explicit target name. Rust/Cargo
1.100.1 probes checked those boundaries, package-name characters, required
binary/test names and cfg punctuation. The reviewer found no remaining semantic
blocker after corrections. This is a local draft pending the policy queue, not
an update to the published PR. Repository checks validate artifact consistency;
the proposed Proverb semantics and process scenarios remain unexecuted.

A fresh review of the P01 version-coexistence delta found that its initial
unification example offered only one eligible compatible version. It now offers
1.4.0 and 1.8.0 to =1.4.0 / ^1.2.0 edges and requires a shared 1.4.0 type, making
independent newest-version selection observably wrong. The review found the
new rejection boundaries isolated. Exact-pin conflicts within one compatible
line were left open by that review and are now resolved by the owner’s P02b
decision. These are still paper fixtures, not executed
package-resolution or type-checking results.

A fresh review of P02 identified missing distinctions in partial-comparator
prerelease matching and overly broad whitespace/wildcard grammar. The rule now
states each comparator's predicate and the adopted parser bounds; the matcher
corpus includes the reported counterexamples. A scratch program using semver
1.0.28 verified all 139 recorded observations, including invalid grammar and
limits. The reviewer verified the corrections and found no remaining blocker.
This validates the intended reference matching behavior, not Proverb package
resolution, source acquisition or execution; those remain unimplemented.

A fresh read-only review of P02b found no semantic blocker. It checked all seven
compatibility-line fixtures, including the same-line failures and the broad-range
alternative, and verified their release tags/manifests and rejection isolation.
That review left P03 feature composition and P17 exact-source reconciliation
open; the owner subsequently selected the P03 core union policy. The
fixtures still describe future resolver behavior; they were not executed as
Proverb package-resolution or mutation tests.

A fresh read-only review of the P03 core feature decision checked all eleven new
fixtures and their manifest inputs. It found that the reserved-feature injection
case also had an exact-cfg disagreement; the case now has only one active edge,
isolating the intended reservation error. The reviewer verified the correction
and found no remaining semantic blocker. That review left defaults/groups,
context boundaries and forwarding open; P03a subsequently settles defaults/groups,
P03b settles contexts and P05 forwarding. The fixtures describe future
resolver/cache behavior; no Proverb semantic verdict or cache observation was
executed by the repository's structural checks.

A fresh read-only review of P03a checked all fourteen defaults/group fixtures and
their manifest inputs. It found that an unknown root CLI feature request was
classified as a manifest rejection despite valid source and manifests. That case
now records the required command failure and forbidden success as an
accepted-source operational scenario, consistent with the workflow fixtures. No
other semantic blocker was found. That review left context boundaries and
dependency forwarding open; P03b subsequently settles contexts and P05 forwarding.
Cargo 1.100.1 probes confirmed default-group activation, explicit
re-enabling, missing-default handling and direct versus indirect feature cycles.
The Proverb fixtures remain paper examples; repository checks do not execute
feature resolution or CLI behavior.

A fresh read-only review of P03b checked all seven context fixtures and the
normal-library/dev-edge interactions. It identified that a platform-keyed union
could silently decide simultaneous multi-target behavior. The rule now covers
one selected target platform plus its host role; multi-target unions remain P24.
A fixture's inactive-edge wording was clarified and an unexercised assertion
removed. No remaining semantic blocker was found. Four offline Cargo 1.100.1
probes confirmed test-feature masking of a production error, the corresponding
normal-check failure, native host/target separation and inactive platform-request
exclusion. These are reference observations, not Proverb results; the proposed
resolver, production-validation and cache behaviors remain paper specifications.

A fresh read-only review of P04a checked the ten platform-table cases, rule/RFC
traceability and pending boundaries. It found no blocking issue in target-versus-
host selection, inactive aliases/build requests, explicit/empty crate edges or
hard predicate validation. Repeated catalogue-key merging and inactive resolver/
fetch/lock policy were left open by that review. P04b subsequently settles
off-platform resolution and lock closure; P06/P11 retain the broader questions.
All 23 fixture manifest inputs were parsed as TOML;
repository checks validate structure and supported source syntax, not the proposed
package-selection verdicts. The Cargo reuse note is an investigation, not a
selected implementation or a claim of measured embedding performance.

A fresh read-only review checked the Cargo probe's assertions and selected Git
provenance. It found a feature-availability case that also selected the newest
release without its feature request. The corrected case requires a legacy feature
only in the older release; removing that request selects the newer one. The
reviewer verified the correction and exact Git provenance, and corrected the
feature-pass API name in the standalone report. The final probe passed ten
scenarios, three adapter rejection checks and two detecting mutations. These are
Cargo/adapter results, not Proverb implementation or proof validation.

A fresh read-only review of P04b checked all nine new fixtures, their 35 TOML
manifests including embedded release metadata, and rule-to-fixture traceability.
It found no blocking semantic issue. The lock scenario was clarified so shared
resolution does not promise cross-platform --locked success without covering the
other required build inputs. The earlier P04a review's pending-policy wording
was qualified as historical. These are paper specifications: no Proverb resolver
or semantic verdict was executed. Repository checks report 0 errors and the same
15 warnings, including pending syntax and explained operational-example gaps.

A fresh read-only review of P05 checked all 21 new fixtures, their 44 TOML inputs
and complete rule-to-fixture traceability. It corrected a proposed mutation that
would have invalidated the manifest before exercising activation; the scenario
now keeps declarations valid and mutates the resolver behavior. The RFC also
clarifies that deferred weak requests participate in the ongoing additive closure.
No blocking findings remain. Limited Cargo 1.100.1 reference probes confirmed
implicit-name and validation behavior. Actual Cargo checks passed with a weak
request alone without compiling a deliberately invalid optional dependency;
changing weak to strong failed at that dependency's marker. Activating the edge
separately compiled it with the forwarded feature. Cargo metadata's graph alone
did not represent this build distinction. These are Cargo observations, not
Proverb semantic executions. Repository checks report 0 errors and the same
15 warnings; the new Proverb examples remain paper specifications.

A fresh read-only review of P06a checked the 14 migrated and four new fixtures,
their 42 TOML inputs and complete rule-to-fixture traceability. It found that the
obsolete-catalogue rejection also referenced a missing key. The corrected case
has a valid source and distinct alias, so restoring that removed syntax would
accept it. No blocking findings remain in shared inheritance, crate-local scope,
feature forwarding, public-edge propagation or selected-root resolution. That
review left P06b/P06c/P11 pending; P06b subsequently settles own-library inclusion. Repository checks report 0 errors and the
same 15 warnings; no Proverb package-resolution or semantic verdict was executed.

A fresh read-only review of P06b checked nine new and five updated/citation-only
fixtures, their 35 TOML inputs and rule-to-fixture traceability. It found no
blocking issue in automatic inclusion, direct/transitive access, item privacy,
private-edge exposure, normal-library test configuration or default preservation.
The existing renamed-library case now explicitly cites the own-library rule.
The pub(crate) case marks its library source as awaiting parser support; initial
checks exposed that limitation rather than executing its semantic verdict.
Repository checks now report 0 errors and 15 warnings, including 95 RFC sources
with pending syntax. That review left P06c/P07/P11 pending; P06c1 subsequently
settles unconditional shared/local repetition. All Proverb cases are still paper
specifications; no package-resolution or semantic execution is claimed.

A fresh read-only review of P06c1 checked seven new fixtures, their 14 TOML inputs
and complete traceability. It found no blocking issue: rejections isolate the
duplicate declarations, the refactored case retains instance/context feature
union, and no earlier RFC 0006 fixture contradicts the rule. A wording caution in
the pending platform brief was addressed: Cargo's inspected source-ID restriction
does not establish the proposed stronger canonical-package restriction. That next
identity/source policy remains undecided; P06c2 subsequently settles overlap
for same-package/source alternatives. Repository checks report 0 errors and the
same 15 warnings. These are paper Proverb examples, not executed semantic verdicts.

A fresh read-only review of P06c2 checked all 14 new fixtures, independently parsed
31 TOML inputs including nested remote metadata, and verified complete rule-to-
fixture traceability. It found no blocking issue: overlap rejections isolate their
error, complementary version conflicts fail resolution, and selected-crate,
optional, development-edge and metadata-only boundaries preserve prior decisions.
Source identity, own-library alias and normal/dev questions remain pending.
Repository checks report 0 errors and the same 15 warnings. No Proverb package
resolution or semantic verdict was executed; these are paper specifications.


P06c3 explicitly migrates the earlier local-only
own-library-private-edge.reject.json case to own-library-exposure.accept.json.
The owner approved Rust-style automatic own-library access without configurable
public authorization after reviewing the Rust comparison. Its binary pub result
is now allowed; library/API privacy rejections remain. Earlier fixture scenario
notes are updated to remove the obsolete automatic-private-edge explanation.
No expectation from another RFC is changed by this migration.

A fresh read-only P06c3 review independently checked all 15 new/migrated fixtures,
parsed 29 TOML inputs, and verified complete Rules citations. Two findings were
addressed: explicit same-instance source requirements now close the path="."
workaround without a false crate-cycle explanation; automatic own-library
authorization for an explicitly published C interface was then tracked as P15
with an open example, subsequently resolved by group 2. No blocking findings remain in the decided scope. Existing library
exposure and item-privacy rejections remain valid. Checks report 0 errors and the
same 15 warnings. All Proverb outcomes are paper specifications, not executed
package-resolution or semantic verdicts; the C case remained open at that review and its semantics remain unimplemented.

A fresh read-only P07 review independently checked all 14 new paper fixtures,
parsed 31 TOML inputs, and verified complete Rules traceability. No blocking
findings remain. Rejections isolate production alias/feature absence, exact cfg
disagreement, incompatible alias instances and within-kind overlap. Optional/weak
forwarding, default unions, normal public authorization and selected test scope
remain consistent. Diagnostic repairs distinguish alias conflicts from cfg or
same-line version conflicts that renaming cannot repair. No existing RFC 0006
manifest verdict is contradicted; P08 and inactive-source/lock questions remain
pending. Checks report 0 errors and the same 15 warnings. No Proverb package
resolution or semantic verdict was executed.


P08 explicitly changes the RFC 0006 root-selection.accept.json and
workspace-root.accept.json scenarios: package edits now discover ancestors, and
direct member selection retains the workspace lock/cache context. The former
no-parent-search/member-local-root behavior was superseded by the owner. These
are local draft scenarios; no other RFC's outcomes are migrated.

A fresh read-only P08 review independently checked all 10 new/migrated cases,
parsed 31 valid TOML inputs and confirmed the one deliberately malformed operational
input. Rule citations and the decision-queue count (16 decided, 17 remaining) were
verified. No blocking findings remain in root discovery, workspace ownership,
feature targeting, dependency-context separation or the expedited review plan.
A minor issue-summary wording error was corrected. Checks report 0 errors and the
same 15 warnings. Proverb package command/semantic outcomes remain unexecuted
paper observations; grouping future work does not accept its unwritten policies.

### Routine Rust/Cargo alignment batch

Under the owner's expedited-review authorization, P09/P10/P13/P14 and conventional
P21 fields are recorded together. Added boundary cases for workspace discovery,
selection and inheritance, path placement/containment, glob lookup/privacy and
manifest defaults/metadata. The earlier RFC-only unknown-key and root-metadata
rejections become warning-only acceptances; unsupported build hooks still reject
with an explicit reason. No decided fixture from another proposal is changed.
The schema version remains available but optional; publication remains an explicit
future command. No registry, lock expansion, new build execution mechanism or
weaker proof boundary is implied. Fresh review and repository validation are
recorded below after completion; no Proverb execution is claimed.

Fresh read-only adversarial review found and corrected Cargo membership details:
literal exclusions/member precedence, unmatched member globs, excluded default
members and nested workspace ownership. It also corrected readme=true semantics,
ignored inherited source fields, and an unrelated unresolved alias in a rejection
case. No blockers remained after review. Exact cfg restatement remains an explicit
Proverb error so a requested program configuration is never silently ignored.
Independent parsing validated 49 TOML manifests across 23 new fixture paths.
`cargo xtask check` reports 592 rules, 334 examples, 98 issues: 0 errors and 15
warnings, including 105 sources with pending syntax. No fixture semantic verdict
was executed; no compiler/model code changed. The RFC stays draft while the three
material policy groups remain open.

### Resolution/distribution group recorded

The owner accepted all four recommendations in group 1: workspace-wide resolution,
authority-based identities, relaxed Git selectors with retained release-tag discovery,
and version-constrained root candidate patches. This does not accept the whole RFC.
Added concrete boundaries for lock contexts, inactive root requirements, forwarded
feature availability, source-family consistency, snapshot identity and patch constraints.
The former unavailable-metadata inputs of binary-only-fetch/platform-resolution-unused
now have resolution rejection cases; their acceptance partners supply the metadata, and exclusive-selectors rejection into acceptance of
tag plus a version assertion. Root override scenarios now use candidate patches;
other draft scope deferrals now refer to pkg.resolve.scope. No other RFC's decided
expectations are changed. Implementation and wire protocols remain separate.

Fresh read-only adversarial review found and corrected source-family comparison
scope (no acquisition of excluded nonmember dev/bin/test sources), patch Git
snapshot-versus-release semantics, ambiguous local-edit wording, and the preserved
alternative/cost table. Strengthened the version-assertion rejection with an actual
eligible alternative release; added inactive exact-cfg and Git patch boundaries.
The reviewer found no remaining blockers. It independently parsed 98 embedded
TOML manifests across 33 changed/new fixture paths. Repository check reports
595 rules, 334 examples, 98 issues: 0 errors and 14 warnings, including 105 pending
syntax sources. No package-resolution or semantic example verdict was executed.
The selected-build coherence wording is clarified without changing its orphan
criterion; that policy remains the next owner discussion.

### Coherence/API group recorded

The owner agreed to both group-2 recommendations. P12 adopts the ordered local-type
ownership check while preserving overlap/law/no-blanket/no-specialization rules.
P15 uses effective client-visible runtime/proof API reachability, retains hard
errors, and gives fixed own-library authorization for explicitly published C APIs.
Added boundary cases for local trait arguments, covered parameters, aliases and
foreign wrappers; hidden/re-exported APIs, inferred public result types, hidden
impls/contracts; and own-library C paths stopping at private dependencies. The
previous own-library C open case now has an accepted proposed outcome. No compiler,
model, trust or other RFC's decided example is changed. The complete RFC remains
draft until the final group and overall review are finished.

Fresh independent review found and corrected two ownership details: local unions
also qualify, and associated type/constant definitions cannot distinguish impls
or participate in selection. Added concrete boundaries for both. No remaining
blockers were reported. Seven offline rustc comparisons of local anchors, parameter
coverage, aliases, ordinary wrappers and overlap matched the intended Rust outcomes;
this is comparison evidence, not Proverb semantic execution. The reviewer validated
23 new/migrated fixture paths and 48 embedded TOML inputs. Repository check reports
596 rules, 334 examples, 98 issues: 0 errors and 14 warnings, including 113 sources
with pending syntax. The stale exact-revisions open fixture is also resolved under
the already accepted group-1 rule. The final P19/P24 brief remains pending.

### Build/native/target group and final audit

The owner approved the final P19/P24 recommendations after confirming the main
reason for declared task inputs is reliable fine-grained build reuse. Added nine
paper boundary cases for task scheduling/enforcement/provenance, native provider
scope and independent multi-target contexts. The protocol and target/runtime
expansions are explicit follow-ups; this records neither a sandbox implementation
nor a measured speed improvement. The audit issue closes; the full RFC remains a
proposal. Earlier review paragraphs above record their then-current local states,
not outstanding policy questions after this consolidation.

Main advanced during the audit. Integration preserves accepted RFC 0007's overlap
rules (logical indices and bounds do not separate impl heads), qualified trait-
application calls, and RFC 0008's proposed explicit logical opening. The earlier
RFC 0006 module-only opening proposal is withdrawn in favor of that separate record.
Its own lemma fixture now uses explicit unfold!, while the implicit-proof rejection
remains. No RFC 0007/0008 fixtures, trust entries or implementation are changed.

A fresh independent read-only final review found a conflict between package source
containment and task-owned generated modules. The source rule now explicitly admits
only provenance-preserving task output references; ordinary paths remain contained.
Re-review of that fix and current-main integration found no remaining blocker.
The integrated tree check reports 626 rules, 362 examples and 106 issues: 0 errors,
15 warnings, including 114 fixture sources awaiting syntax and documented operational
coverage warnings. An independent TOML parse covers 724 virtual manifests and all
13 RFC TOML blocks; the two deliberately malformed inputs are the duplicate-library
rejection and the invalid-nearest-manifest discovery scenario. These are metadata
checks, not execution of package, proof, task, link, harness or cache semantics.
The full RFC returns to proposed; its separate acceptance issue remains open.

### Second Rust/Cargo audit

The owner approved the eight revised recommendations. The design now composes
active platform requests, uses Cargo inheritance for supported fields, permits
structural cfg and its two helpers, and follows Cargo test flags and target
scheduling. Invalid registration remains an error. The prior placement and
platform overlap decisions in the historical reviews above are superseded.
The fixture verdict changes are confined to this proposed RFC.

A fresh independent review found stale rule text and incomplete boundary cases.
The revision restores ignore semantics, tests active public and conflicting cfg
requests, and makes the scheduling case observe children after an abort. Re-review
found no blocker. The new package scenarios remain paper examples.

### Explicit receiver modes in qualified calls

The owner confirmed that short and long trait-qualified calls use ordinary
argument modes. The accepted method-collision fixture now writes `A::n(&s)`
for an `&self` method. The matching mode-rejection fixture omits the marker.
