# 190. Proposed proof tests in module specs

All rules here belong to [RFC 0190](../design/rfcs/0190-proof-tests.md).
They are proposed amendments to [module specs](51-proposed-module-specs.md).
Unmarked items retain their existing meaning, including ordinary uses of
a name spelled `todo`.

## An open client program

r[mod.spec.proof-test]
Add `#[proof_test]` to the closed table in `syntax.attr`. It takes no
arguments. It marks a private free `fn` written
directly in a `spec mod` and its copy directly in the paired `impl mod`.
Each has exactly this one attribute, no visibility, a body, an omitted
result and no `gives`. Neither is `extern`, `trusted`, a logic function,
an accessor or a test entry point. Generic parameters, ordinary parameters,
bounds and `needs` are allowed. The body contains at least one
`prove!(P)` statement with a written proposition in the protected part
of the test. It must be in an ordinary statement position eligible for
a marker as defined below, whether or not it has one. Report a missing
claim at the function name. A placeholder `_` in place of the entire
proposition does not qualify.

Select the enclosing modules as usual. In a selected module inspect
the original syntax of the two declarations before selecting anything
inside them (`cfg.selection`, `cfg.helpers`). Require the literal
attribute. A `cfg_attr` cannot supply it. Reject `#[cfg]`, `#[cfg_attr]`
and `cfg!` anywhere on or in either declaration, including replacements,
at that configuration construct. In particular, a conditional cannot
remove the only claim. An ordinary run-time `if` is allowed.

This item is open under `mod.spec.items` even if it has no markers.
It is the only exception here to `mod.spec.final`. It participates in
the ordinary name collision and completeness rules. With an active
implementation a copy is required, even if unused. A copy without an
active test of that name in the spec is an error. With no active
implementation, check the declaration's signature and marker structure,
report the module incomplete and issue no proof verdict on its body.
The artifact restrictions of `mod.spec.complete` apply. No declaration,
including a proof test, may refer to a proof test by name as a program
item. Report a forbidden use at the reference. Matching the two
declarations by name is allowed.

## The comparison

r[mod.spec.proof-test.copy]
In the marked spec body a marker is a `by` block of an explicit
`prove!(P)` statement whose entire contents are the single bare
identifier `todo`. The statement is directly in the function's ordinary
statement list or an ordinary block in that body. It cannot be in a
nested declaration, closure, proof term or another `by` block. The
proposition cannot be the placeholder `_`. The marker is recognized
before name resolution. It binds nothing. A final semicolon *inside*
the block, a qualified name and a call are different syntax. Other
occurrences of the identifier are ordinary names.

Before ordinary `mod.spec.restate` checks, compare the two
parsed declarations from the attribute through the closing brace in
source order. Ignore whitespace and ordinary comments. Require the same
syntax nodes and child order, token kinds and token spellings, including
identifiers, attributes, parentheses, operators and literal spellings.
At a marker require a corresponding `by` block, keep its delimiters and
skip comparison of just its contents. An empty replacement or the
unchanged single `todo` is an error at the replacement block. Inside
a replacement also reject any nested `prove!(P) by { todo }` at the
inner block, regardless of its position or any binding named `todo`.
There is no matching by similarity or by the truth of the goals. In particular signature renaming, changing the condition of
a branch, adding a return, weakening a claim and deleting a call outside
the markers are errors. Report a mismatch at the first differing part of
the copy and identify the corresponding place in the spec. Missing items
use the existing completeness diagnostic.

## Checking the copy

r[mod.spec.proof-test.scope]
Apply `mod.spec.closed` also to the protected test body, including
inferred calls, selections, operators and evidence. Treat its own
parameters, locals and binders outside replacements as written in the
spec. A declaration restated from the spec is a spec declaration as
usual. Resolve the completed function in the merged module once.
Reject an implementation-only resolution outside a replacement even
when reached through a path, method, import, implicit conversion or
trait selection. Apply `mod.spec.final` to every protected opening as
in a signature. The exception for non-logic function bodies does not
apply. No `unfold!` or definition in `names!` there may open a body
written in the implementation or one that depends on its private
declarations, even transitively. Use the existing diagnostics at the
selection or opening. Ordinary function bodies outside proof tests keep
their existing exceptions.

A replacement sees the same lexical scope as an ordinary proof in the
implementation, including private helpers. Its bindings and openings stay
local to that block. It cannot supply declarations to the
surrounding statements, change the proof goal, mutate runtime state,
acquire permissions, transfer control to or from enclosing code, or
introduce a trust boundary. Each replacement must check as a proof of
the protected goal in the state at that statement. It must not supply
type or name choices for any protected expression. In particular, resolve
and type the goal and preceding statements independently of the
replacement, then check the replacement against that goal.

r[mod.spec.proof-test.check]
Check the completed copy once as an ordinary function, including every
ordinary obligation and each `prove!` under `logic.prove`. No second
body exists. A marker contributes no assumption, axiom or proof search.
The only facts available later are those an ordinary completed statement
would establish. Failure of a replacement identifies its protected goal
and the failing proof in the copy. Check active tests in normal checking
and builds, regardless of runtime test selection. They have no runtime
entry, exported theorem, implicit client fact or code generation root.
A proof of a public law still needs an explicit declaration.

This rule concerns verification of the commands on the paths where
they are reached under the stated contract. It makes no additional
termination, reachability or consistency claim. It requires no mutation
pass. A cached success depends on the selected declarations, their
pairing, both bodies and the ordinary dependencies of the completed
proof, including those of private helpers. Recheck after changes to
these inputs as required by the usual incremental contract.
