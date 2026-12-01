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

The accepted per-entry alias syntax is also illustrated directly under
`mod.import.forms`. Its executable source cases must accompany the parser
implementation: the current repository validator uses the old parser and
cannot parse `import p::{x as y};` yet. The source cases here use direct
aliases to test namespace behavior independently of that parser change.

The design PR supplies expected outcomes. The separate implementation
PR must reconcile the Rust and Lean frontends and execute the cases;
repository annotation checks alone do not establish compiler correctness.
