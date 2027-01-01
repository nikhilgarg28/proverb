# 19. Configuration and tests

[RFC 0006](../design/rfcs/0006-code-organization.md) defines these rules.

## Targets and configuration

r[org.targets]
The default library root is `src/lib.prvb`, the default executable root is
`src/main.prvb`, and extra executables have roots `src/bin/name.prvb` or
`src/bin/name/main.prvb`. Proverb.toml can give an explicit root for a named
target under pkg.target; one (kind, name) has one root. Auto-discovery follows
the manifest's autolib/autobins/autotests switches. `bin.prvb` is not an automatic alias.
Integration targets are `tests/name.prvb` or `tests/name/main.prvb`.
Directory and file forms for the same target conflict. Roots define distinct
crates even in one package; an executable uses the package library through
its declared library dependency name, never through `crate::`.

r[cfg.predicate]
`#[cfg(predicate)]` accepts true, false, a declared flag, a declared
`key = "value"`, all(...), any(...) or unary not(...). Lists, including
not's single argument and cfg's single predicate, allow a trailing comma.
Strings may be ordinary or raw literals. A raw literal starts with r, zero or
more # characters and a double quote, and ends with a double quote followed by
the same number of # characters; its contents have no escapes.
Empty all is true; empty any is false. Multiple cfg attributes
conjoin. Unknown names/values and invalid arity are errors even in inactive
inline declarations. Built-in flags are test, debug_assertions, proc_macro,
unix and windows. Built-in keys are target_arch, target_os, target_family,
target_env, target_abi, target_vendor, target_endian, target_pointer_width,
target_feature, target_has_atomic and panic. Facts describe the selected
crate build and target, never the host. The target/toolchain declares legal
values; repeated values denote set membership. unix/windows reflect membership
in target_family. debug_assertions follows the selected build profile;
proc_macro is false while no such crate kind exists; panic is "abort" under
the current abort-only runtime. User inputs cannot redefine built-ins or
invent target capabilities. The reserved feature key is supplied by cfg.features;
its permitted values come from that package's feature declarations, not cfg.values.

r[cfg.placement]
Cfg gates a complete syntactic form at a supported attribute position: modules
and items, including the declarations of a C import; impl members; statements;
and expression positions, including list elements, the corresponding struct
field, pattern field and match-arm positions, and a closure's parameters.
Removing a list element removes its separator. The selected source must form
a valid program in that position. There is no arbitrary token substitution and
no cfg on an individual needs/gives clause. Inside a declaration, nothing but
an impl member and the contents of a body is gated, whether cfg is written
there or supplied through cfg.helpers: not a parameter or generic parameter of
a declaration, a field, a variant, a trait member, an element of a type or an
entry of a use tree. A declaration that is selected is therefore the one
written; configuration decides only whether it is selected. A gated module
gates its descendants.

r[cfg.helpers]
The fixed built-in cfg!(predicate) produces the Boolean literal selected by
cfg.predicate. It does not remove any surrounding source. Ordinary name, type,
ownership and proof checks still apply to both branches of an if using cfg!.
The attribute #[cfg_attr(predicate, attributes...)] supplies its listed attributes
in place when true and supplies none when false. Supplied attributes, including
nested cfg_attr, must use supported syntax and be valid for that position.
Check predicates in loaded source even under an inactive enclosing form or
attribute. Expand cfg_attr and apply cfg before discovery and semantic checking;
a selected path attribute obeys the ordinary source boundary. These helpers use
the same declared inputs as cfg. General token selection is deferred.

r[cfg.selection]
The compiler parses the syntax and cfg predicates in files it loads, selects
active forms, then resolves, types, proves and lowers only the resulting program.
Inactive code need not resolve names or discharge proofs and contributes no
core, runtime code, discovery metadata or implementation. An inactive
out-of-line module is not opened and need not exist. Inactive inline source
still must be syntactically well formed. Gating a module does not grant
access to declarations absent from the selected program.

r[cfg.inputs]
The package manifest declares exact user flags and permitted key values. A build
selects those options explicitly for each package; all its crates inherit
them, with target facts and test mode determined per crate. Dependency
options are explicit resolved inputs, never inherited from similarly named
flags in the caller. In one build graph each selected package instance has one
resolved exact user-option set, excluding additive features under cfg.features;
conflicting exact requests for that instance are diagnosed,
not silently unioned or satisfied by duplicating the instance. Coexisting
versions may have different option sets.
An independent invocation may select a different set. Arbitrary environment
variables and directory contents cannot set cfg. A selected program alone
is checked; no theorem about all possible configurations is implied.

r[cfg.features]
Feature names are declared in the package manifest's features table or synthesized
for optional requirements under cfg.feature-forwarding; an empty array declares
a leaf feature and local groups expand under cfg.feature-groups.
A dependency requirement's features string array
requests named features of the selected dependency, not the caller. Within one
build context, requests on active edges to the same resolved package instance
combine by set union. An omitted or empty request adds no explicit features and
does not forbid other edges from enabling them. Requirements declared only for
unselected crates supply no build requests. Different feature requests do not
create distinct package instances.
Candidate metadata must declare every feature requested by the resolution graph,
including platform-inactive requirements under pkg.resolve.platforms; missing
feature names are resolution errors if no eligible candidate can supply them.
The enabled set from build-active requests supplies cfg(feature = "name") in
that package's crates in that context. Unknown predicate values are errors even in inactive loaded
source. The feature key cannot be redeclared or selected through ordinary cfg
inputs. Exact cfg selections remain subject to cfg.inputs and are never unioned
as features. The complete selected program undergoes ordinary name, type,
ownership and proof checking; enabling another feature does not establish that
the program remains valid. Defaults and root requests follow cfg.feature-defaults.
Build-context boundaries follow cfg.feature-contexts. Dependency activation
and forwarding follow cfg.feature-forwarding.

r[cfg.feature-groups]
Each features-table value is a string array of local feature names and the
dependency activation/forwarding entries under cfg.feature-forwarding.
Enabling a feature enables its own name plus all transitively named features;
the effective set is the least closure of the requests under these declarations.
Duplicate references are idempotent. All local references must name declared
features, including references in groups not enabled by this build. A direct
self-reference is an error. Indirect cycles are permitted and terminate by
visiting each feature once. Group names and leaves alike supply feature cfg
values. Synthesized optional-dependency features count as declared local names.
The default group follows these same expansion and validation rules.

r[cfg.feature-forwarding]
In a feature group, dep:alias activates optional source requirements named by
that package's manifest key. alias/feature requests a named feature through each
eligible declaration with that key and also activates it if optional.
alias?/feature requires the key to name an optional requirement; it forwards
through already active eligible declarations in this consuming package and
feature context, without activating an optional entry. Thus an active non-optional
development entry sharing the key can receive a weak request while the optional
normal entry stays disabled. Its presence does not contribute the disabled normal
entry's own requests or enable its associated local feature. Another package's
use of the same dependency instance does not activate this package's edge or
satisfy weak forwarding through it. Weak requests are retained until the activation
closure settles, so declaration/traversal order does not matter.
Names here are exact manifest dependency keys, not normalized source aliases or
published package names. Keys may be declared in shared or crate-local tables;
feature declarations do not widen their scope. Build forwarding follows only
eligible crate/platform/kind edges; it does
not grant an alias or public exposure to a crate lacking that edge. An activated
edge contributes its ordinary features/defaults as well as forwarded requests.

Each optional requirement synthesizes alias = ["dep:alias"] unless an explicit
feature of that name exists or dep:alias appears anywhere in the feature table,
even in an unrequested group. An explicit same-named feature remains ordinary
and must state its members; no activation is appended to it. For an optional
requirement on an eligible build edge, a strong alias/feature request also enables
that local alias feature if it exists, including an explicitly declared one;
it never invents a suppressed feature.
dep:alias itself adds no local cfg name. Source predicates and incoming feature
requests can use synthesized names but cannot use a suppressed undeclared name.

Local names, entry syntax and referenced dependency keys are validated even in
unrequested groups. dep:alias and alias?/feature require optional dependencies;
alias/feature also permits ordinary and development dependencies. Each optional
requirement must occur in a dependency activation/forwarding entry after implicit
features are synthesized. Forwarded names must be ordinary dependency feature
names, not nested forwarding expressions. Availability of those names in a
dependency is a candidate-resolution constraint when the forwarding request
participates in the resolution graph. Resolution expands requested features on
retained requirements without platform filtering under pkg.resolve.platforms;
this is distinct from build forwarding. Root optional requirements and all root
feature groups participate in lock resolution under pkg.resolve.scope, without
turning on their build features. Effective build features, optional activation and pending weak
requests are resolved together to their least additive closure under the existing
context boundaries. They do not merge exact cfg selections or bypass checking.

r[cfg.feature-defaults]
Each active inter-package dependency edge requests the selected package's declared default
feature in addition to its explicit features, unless that source requirement
sets default-features = false. The field is Boolean and defaults to true. If
the selected package declares no default feature, the automatic request adds
nothing; an explicit request for an undeclared default is still an unknown
feature error. Same-package library edges use their package's resolved features
and do not introduce another default request. Opting out removes only that edge's automatic request, never
another edge's request or an explicitly requested default. A selected root
package similarly requests its own default unless --no-default-features is
given. --features accepts explicit root feature names separated by commas or
spaces and may be repeated. A bare feature name applies to every selected
package that declares it and is an error if none does. `package/feature` selects
the feature of one selected package by its manifest name. An unselected
package, an ambiguous package name or an undeclared feature is an error.
These requests remain additive and undergo group expansion. Root flags neither forward feature names
nor disable defaults throughout dependencies. A caller can therefore observe
defaults enabled by another active caller in the same build context. Effective
feature inspection/diagnostics identify enabling roots, edges and group paths;
they do not interpret an opt-out as a graph-wide veto.

r[cfg.feature-contexts]
For a validation graph with one selected target platform, feature requests
combine per resolved package instance and compilation role. Host-tool dependencies and their
transitive dependencies have a separate union from target-library dependencies,
even when host and target platforms coincide. An inactive platform-specific edge
contributes no feature or default request. Development edges contribute only for
packages whose own tests are selected; a dependency's development edges are not
inherited by its consumers. Within the test graph, active development requests
and ordinary requests combine for the same instance, role and platform, including
requests reaching a normal library with test unset. Setting test per crate does
not itself split that union. The production-validation graph under test.integration
excludes development edges and recomputes features from its own active requests,
using the same selected root feature flags. Distinct contexts do not create
per-caller package instances or relax version-selection and exact-cfg constraints.
Artifacts from different contexts may share work only under cfg.identity; equal
package versions alone do not authorize mixing incompatible configurations.
Declared host tasks follow pkg.build-task; their exact entry protocol is deferred.

r[cfg.target-contexts]
Selecting several target platforms in one command creates independent build
contexts, semantically equivalent to separate invocations with the same roots and
options. Each target has its own feature unions, exact cfg checks, selected
declarations and body/proof checking, with its own host-tool context; neither
target nor host feature requests leak across those invocations merely because
they are batched. Acquisition and source selections share the workspace lock.
Cache work may be shared only when the relevant dependencies are equal under
cfg.identity, including between identical host contexts. This does not split
per-caller instances within a context or relax conflicting exact requests there.
Production and test validation remain separate under test.integration.

r[cfg.identity]
Configuration, including the effective feature union and its build context,
participates in crate, signature, proof, code and discovery artifact identities.
Reuse requires equal relevant selected declarations,
target facts, contracts, layouts and implementation/lookup dependencies.
A changed cfg can activate a new name or impl and must invalidate affected
lookups, including cached absence. It must not reuse an artifact checked
under incompatible assumptions. Equal unaffected items may share cached
work only after those dependencies are established equal.

## Tests and reporting

r[test.declaration]
`#[test]` marks a named module-level non-generic function with no ordinary
parameters and a concrete result implementing the designated
`std::test::Termination` trait. An omitted result means `()`, which implements
it. A method merely named report or a lookalike trait does not qualify.
A test cannot be an associated method, a nested local function, logical
function or foreign declaration. Tests may be placed in any module of a
test-enabled target. No visibility modifier, filename or mandatory mutable
Test parameter is required.

r[test.inclusion]
A test attribute implies cfg(test) for that function. It is absent from a
normal build; helper declarations need their own cfg or a containing gated
module. The harness enumerates active annotated functions from metadata;
it does not scan runtime names or rely on public visibility. `TestResult`
and assertion helpers are ordinary explicitly imported `std::test` library
APIs available in normal code; using them does not enroll a function as a test.

r[test.result]
Assertion helpers such as `expect_eq(&actual, &expected, "message")` return
TestResult and neither implicitly abort nor accumulate failures. `?` transfers
an error using ordinary Result/Try semantics. Ignoring an error does not change
the harness's final verdict: a normal return is interpreted through Termination.
A TestFailure owns its custom message, call-site source location and available
expected/actual diagnostic renderings. It never retains a borrow of test locals.
The compiler supplies caller-location metadata to the designated std::test
helpers; ordinary wrappers must explicitly forward a location to preserve the
original site. These functions do not capture caller expression text.
Owned diagnostics use bounded storage with explicit truncation in the initial
library, including a no-needs `TestFailure::message(&str)` copying constructor.
They require no ambient allocator. More capable constructors must declare their
resource requirements. Helpers cannot grant an equality fact on an Err path.

r[test.termination]
The designated trait has `fn report(self) -> Report`, with no needs and no
additional gives. Report is the ordinary std::test enum `Passed` or
`Failed(TestFailure)`. The harness invokes report exactly once on the returned
value. The implementation for () returns Passed. Result<T, E> implements
Termination when T implements Termination and E implements the designated
`IntoTestFailure` trait: Ok(t) delegates to t.report(), while Err(e) returns
Failed(e.into_test_failure()). IntoTestFailure has the consuming, no-needs
method `fn into_test_failure(self) -> TestFailure`. Both protocols permit
linear implementing types, but their checked bodies must consume all their
resources. TestFailure's conversion is identity; std also supplies a u32
error-code conversion with bounded owned diagnostics. Other error conversions
are explicit implementations, not an overlapping blanket Debug implementation.
There is no implicit discard of an error. TestResult is the ordinary alias
Result<(), TestFailure>. Custom implementations obey ordinary coherence and
may choose their own verdict; a passing report is not a proof of correctness.
This protocol does not change executable main signatures.

r[test.report]
Returning from the test is followed by checked report conversion, cleanup and
consumption/serialization of the owned Report by the child runner. Only then
may it emit a final outcome. No borrow of a test local may escape in the report.
The runner owns its transport resources; it grants no reporting or allocation
permission to the test or its report method. Abort, timeout or failure during
conversion, formatting, cleanup or transport cannot count as a passing test.
Structured error fields survive the TestFailure identity conversion. Failure
reporting is enabled in every build profile, independently of debug elision.

r[test.permissions]
A generated test entry may supply only runtime root permissions allowed by
the ordinary executable-entry policy. Each test's needs lists those roots
explicitly; arbitrary logical facts, ownership permissions or unavailable
roots cannot be conjured by the harness. Other resources are constructed by
checked setup code inside the test or helpers. A test permission is not a
new trusted proof rule, and tests have all normal contract and ownership checks.

r[test.cleanup]
An early return or ? from a test performs the existing cleanup for exactly
the scopes it leaves, including using exits. A live linear resource must be
consumed or transferred, never forgiven because the test failed. A local
try block can capture a TestResult for handling after explicit cleanup under
RFC 0002. Abort remains process termination without unwinding. Test helpers
establish no proof of equality on failure, and successful checks grant only
their specified continuing-path contracts.

r[test.isolation]
The initial host harness runs each selected test in a fresh child process,
up to a configurable jobs bound, reusing built executables. Each child
executes exactly one selected test and reports a framed outcome separate
from captured stdout/stderr. A parent declares success only after a valid
success outcome and normal successful child exit. Abort, signal, timeout,
missing/corrupt outcome and unexpected exit are failures, not passes or
implicit expected-abort tests. Finish the selected tests in the current target executable despite individual
test failures. By default a failed target stops launching subsequent target
executables. With --no-fail-fast, proceed through the remaining targets. The timeout covers
child startup and execution. Isolation covers process state, not files,
network services or subprocesses intentionally left running by a test.
Process pools that reuse a worker for multiple tests are deferred.

r[test.integration]
Unit-test mode sets test only for the crate under test. Integration tests
are separate crates with test set and depend on the normal library build
with test unset. Neither mode enables test in dependencies. That normal library
still uses the test graph's feature union under cfg.feature-contexts.
A bare `proverb test` checks the normal selected production targets as well
as test targets, including ownership and proof checking. Production validation
uses its own graph without development edges or their feature requests; clearing
test while retaining test-expanded features is insufficient. Any failure of
this validation fails the command even if every selected test passes. Unit-test,
integration-library and production-validation artifacts can differ; reuse follows
cfg.identity. Production validation requires checking and proving, not an extra
executable or code generation solely for this validation.

r[test.selection]
Discovery records a unique identity consisting of the package instance, target
kind and name, and module/function path. Command-line package and target
selectors establish the scope: --lib, --bin NAME and --test NAME select library
unit, binary unit and integration targets. The ordinary positional filter matches
a substring of the module/function path; the harness flag --exact matches that
path exactly within the selected targets. --exact does not require one match.
A filter selecting zero tests is successful if the other command checks pass;
--require-match makes zero selected tests an error across the command after
name and ignore filtering. An unknown requested package or target is an error.
--no-run builds and checks selected test targets. Harness flags after -- include
--list (discovery without execution), --ignored (only ignored tests) and
--include-ignored (both ignored and ordinary tests). Mark ignored tests with
#[ignore] or #[ignore = "reason"]. Ignored tests still type/proof check. -j N or --jobs N controls build concurrency.
The harness option --test-threads N bounds concurrent test children within
a target, with --test-jobs as an alias. --timeout D limits each test, including
startup. --watch can repeat the same selection. Unsupported execution platforms
are diagnosed. Only tests that execute can report passing verdicts.

r[test.cache]
Discovery metadata is cached separately from bodies. A body-only test edit
invalidates that item's checking/code and dependent linked artifacts, not
all item bodies in its module or crate. Proof caches include the exact
logical dependencies. Production-validation results may be reused across test-only
edits when their actual source, graph, configuration and lookup dependencies remain
unchanged; test-expanded checks cannot substitute for those results. Development
builds use the direct backend, bounded
cross-item optimization and reusable objects; a warm watch service may
retain query state. Execution filtering never changes which active source
is well typed in a selected target. Successful prior executions are not
reused as fresh test results, except that a test whose executable code, the
code it reaches, its declared inputs and its configuration are unchanged may
report its previous result, marked as cached; asking to rerun runs it. A
test that reads undeclared files, environment or time is never reused. This
is a proposed revision under RFC 0013.
