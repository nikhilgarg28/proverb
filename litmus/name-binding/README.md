# Name-binding decisions

These source cases pin the accepted N1-N15 scope, namespace, visibility
and import decisions. Each accepted or rejected source is normative.
Multiple files/packages use the existing `// file:` fixture convention,
which supplies explicit package names rather than reading manifests.

N16's filesystem boundary also requires artifact tests: a normal package
declared as `net` must retain that name after moving from `net/` to
`net_copy/`; missing/invalid naming metadata must be rejected; moving a
source file between internal directories changes its module. Those tests
must exercise the agreed manifest loader, not pretend that this source
fixture convention validates the still-pending manifest encoding. They
are tracked in `issues/name-binding-implementation.md` and the format
decisions associated with package-management PR #36.

Per-entry alias cases accompany the parser implementation. The name-binding
frontend verdict test checks accepted/rejected results independently of the
recorded diagnostic snapshots. Backend integration exercises aliases,
coexisting type/function names, duplicate private helpers and a forward
block-local function call through checked core, sanitized C and native code.

The design PR supplies expected outcomes. The separate implementation
PR must reconcile the Rust and Lean frontends and execute the cases;
repository annotation checks alone do not establish compiler correctness.
