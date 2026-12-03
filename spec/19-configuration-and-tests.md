# 19. Configuration and tests (proposed)

Proposed by [RFC 0006](../design/rfcs/0006-code-organization.md). None of
these syntax, manifest or harness additions is implemented by this record.

## Targets and configuration

r[org.targets]
The default library root is `src/lib.prvb`, the default executable root is
`src/main.prvb`, and extra executables have roots `src/bin/name.prvb` or
`src/bin/name/main.prvb`. Proverb.toml can give an explicit root for a named
target under pkg.target; one target name has one root. `bin.prvb` is not an automatic alias.
Integration targets are `tests/name.prvb` or `tests/name/main.prvb`.
Directory and file forms for the same target conflict. Roots define distinct
crates even in one package; an executable uses the package library through
its declared library dependency name, never through `crate::`.

r[cfg.predicate]
`#[cfg(predicate)]` accepts a declared flag, a declared `key = "value"`,
`all(...)`, `any(...)` or unary `not(...)`. Empty all is true; empty any is
false. Multiple cfg attributes conjoin. Unknown names/values and invalid
arity are errors even in an inactive inline declaration. The built-ins
`test`, `target_arch`, `target_os`, `target_env`, `target_endian` and
`target_pointer_width` describe the selected crate build and target, never
the machine running the compiler. User keys cannot redefine built-ins.

r[cfg.placement]
Cfg applies to whole module declarations, functions, types, traits, imports,
constants/statics and impl blocks. A function includes its whole signature,
contract and body. Cfg on an individual field, variant, parameter, trait/impl
member, expression, statement or contract clause is rejected. A gated inline
module gates every descendant without repeating attributes. There is no
cfg expression, cfg_attr, conditional token insertion or inline cfg block.

r[cfg.selection]
The compiler parses the syntax and cfg predicates in files it loads, selects
active declarations, then resolves, types, proves and lowers only those.
Inactive code need not resolve names or discharge proofs and contributes no
core, runtime code, discovery metadata or implementation. An inactive
out-of-line module is not opened and need not exist. Inactive inline source
still must be syntactically well formed. Gating a module does not grant
access to declarations absent from the selected program.

r[cfg.inputs]
The package manifest declares user flags and permitted key values. A build
selects those options explicitly for each package; all its crates inherit
them, with target facts and test mode determined per crate. Dependency
options are explicit resolved inputs, never inherited from similarly named
flags in the caller. In one build graph a package identity has one resolved
user-option set; conflicting requests are diagnosed, not silently unioned.
An independent invocation may select a different set. Arbitrary environment
variables and directory contents cannot set cfg. A selected program alone
is checked; no theorem about all possible configurations is implied.

r[cfg.identity]
Configuration participates in crate, signature, proof, code and discovery
artifact identities. Reuse requires equal relevant selected declarations,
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
implicit expected-abort tests. A failing child cannot prevent scheduling
other selected tests unless fail-fast was requested. The timeout covers
child startup and execution. Isolation covers process state, not files,
network services or subprocesses intentionally left running by a test.
Process pools that reuse a worker for multiple tests are deferred.

r[test.integration]
Unit-test mode sets test only for the crate under test. Integration tests
are separate crates with test set and depend on the normal library build
with test unset. Neither mode enables test in dependencies. A package with
both unit and integration tests may therefore have two library artifacts.
A bare `proverb test` checks the normal selected production targets as well
as test targets; passing only a test configuration is not production validation.

r[test.selection]
The harness accepts a fully qualified test identity consisting of package,
target and module path, with optional name filters. `--exact` requires an
exact match; an explicit filter matching no tests is an error. `--list`
reports discovered metadata without executing tests; `--no-run` builds and
checks the selected test targets. `--ignored` selects only tests marked
`#[ignore("reason")]`, and `--include-ignored` includes them with normal
tests. Ignored tests still type/proof check. `--jobs N` bounds concurrent
children; `--timeout D` sets a per-test limit. An invalid selection or
unsupported execution platform is diagnosed, never reported as a pass.

r[test.cache]
Discovery metadata is cached separately from bodies. A body-only test edit
invalidates that item's checking/code and dependent linked artifacts, not
all item bodies in its module or crate. Proof caches include the exact
logical dependencies. Development builds use the direct backend, bounded
cross-item optimization and reusable objects; a warm watch service may
retain query state. Execution filtering never changes which active source
is well typed in a selected target. Successful prior executions are not
reused as fresh test results without an explicit future policy.
