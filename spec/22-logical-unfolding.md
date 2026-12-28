# 22. Explicit logical unfolding

**Proposed by RFC 0008.** The owner authorized implementation in PR #59
assuming this design will be accepted, and selected proof-producing expressions.
This chapter states the design; it does not claim complete implementation.
**RFC 0046 (accepted, not built)** revises `logic.unfold.application`,
`logic.unfold.scope`, `logic.unfold.privacy` and
`logic.unfold.dependencies`, and adds `logic.unfold.open` and
`logic.unfold.signature`: `unfold!` names a body rather than proving an
equation, replacing the proof-producing expression selected earlier.
Sentences marked (U1) or (U2) follow its decided questions
(`issues/unfold-term.md`).

## Context and access

r[logic.unfold.context]
A member explicitly written in an inherent or trait implementation has an
implementation context consisting of its resolved declaring module and the
receiver's canonical outer type constructor or primitive type. Module identity
includes its owning crate/compilation unit; textual paths, shared packages and
physical source files do not equate different module trees. Separate
implementation blocks for that constructor in one module share a context.
Descendant contexts inherit permission to open ancestor definitions; this is a
directional permission, not an equivalence merging parent, child and sibling
contexts.
Aliases preserve the underlying constructor; equal models, layouts, short
names or erased indices never merge unrelated constructors or modules. Built-in
constructors retain their distinct identities (including tuple arity). This
rule permits no implementation placement otherwise forbidden by the language.

r[logic.unfold.lookup]
To open an implementation member's logical body, the current definition must
itself be an implementation member with the same canonical receiver constructor,
and its module must be the callee definition's module or a descendant in the
same resolved module tree. The callee must also be visible and resolve to one
explicitly supplied member of a unique applicable implementation. Ancestors
and siblings have no reciprocal body permission, even for a public declaration;
imports, aliases and re-exports retain the original definition's module. All ordinary bounds, type and logical arguments, index equality,
and coherence checks precede this permission check. A matching context does not
select an implementation or equate different applications. No context is gained
by a free function, caller, alias, nested named helper, trait default or release
specialization; a separately checked helper uses its own declaration context.
Lexical proof blocks retain their enclosing definition's context.
The members `bytes`, `valid` and `reads` of the classes of `bytes.class`,
which no one writes, are opened wherever the fields of their type are
visible (`bytes.value`). The same holds for `zero` of `Zeroable`
(`transmute.zeroed`).

r[logic.unfold.helpers]
An ordinary free pure logical function may be explicitly opened from its
resolved declaring module or any descendant in the same module tree, whether
the opening occurs in a free function or implementation member. Ordinary name
visibility is still required. Ancestors, siblings and other module trees cannot
open its body merely because the declaration is public. An implementation
member instead uses `logic.unfold.lookup`, even when a free-function caller is
in the member's declaring module. Publication exposes a function's signature, not permission to open its
body. Helper calls inside an opened body remain opaque until separately opened
under their own access rules.

r[logic.unfold.privacy]
An opening preserves all identities resolved at the body's definition site;
it neither captures caller names nor grants access to private declarations or
fields in written source. The body of a visible member may expose logical facts
inside authorized same-module or descendant contexts, but inaccessible names
within it cannot be named by the caller or opened as additional helpers. An
opening never widens the ordinary visibility of a field, method or helper;
this rule does not prescribe whether the language uses a private-by-default
module rule or how visibility is spelled. Exporting
a lemma about an opened definition requires its entire signature to satisfy
ordinary visibility; clients may use the lemma without gaining body access.
This includes a signature that writes `unfold!` (`logic.unfold.signature`):
its expansion must satisfy ordinary visibility where the declaration is
visible, and a body that names a private field or helper cannot be exported
that way.

r[logic.unfold.defaults]
A trait default is checked once with Self abstract and has no implementation
context. Calls to trait members there use their declared contracts and laws,
not default bodies. An inherited default retains this status in each
implementation, even if no override is present or the trait is in an otherwise
authorized module. An explicitly supplied override has its own implementation context;
opening a wrapper does not open any inherited default it calls.

r[logic.unfold.generic]
A generic implementation is checked with its parameters abstract and only its
declared bounds. A logical body may be opened only when its supplied declaration
and applicable implementation can be selected in that abstract environment.
A call available solely through a parameter's trait evidence remains opaque.
Opening a member of Wrap<T> does not use an implementation specific to Wrap<u32>
unless ordinary type checking already establishes that application. Development
and release builds admit exactly the same openings.

## Explicit operation

r[logic.unfold.application]
`unfold!(f(args))` is a built-in logical expression. Its type is `f`'s
result type at `args`, and its value is one instantiated outer layer of the
selected definition: the body with `args` substituted, in which calls stay
calls. Its callee is a declaration path or a method that ordinary
resolution selects as one named pure logical declaration, including import
aliases; an indirect function-value call supplies no openable declaration.
It first checks the call's ordinary argument types, bounds, needs and other
declared obligations; context access discharges none of them. Full type and
logical arguments and captured versions of value arguments are retained.
When the result type is `Prop`, `unfold!(p(args))` is a proposition, not a
proof of it; `@(unfold!(p(args)))` is the type of its proofs. It does not
execute a runtime call or consume a permission, and is rejected in run-time
positions. Within a logic fn's body, an `unfold!(h(..))` is part of that
body: a later `unfold!` of the enclosing fn shows `h`'s body there, and
opening the enclosing fn depends on `h`'s body as well. A body may not
open its own fn, directly or through the bodies it opens
(`logic.unfold.checked`). The `!` and parentheses are required built-in
syntax, not an invocation of a user macro.

r[logic.unfold.scope]
Two logical terms are *equal up to written unfolding* when they are equal
after each `unfold!(e)` written in them is replaced by `e`, in any number
of positions. A goal `a === b` whose sides are equal up to written
unfolding is proved by a hole (U1); in the chapter 13 core the proof is
reflexivity, which the kernel checks by unfolding the definition. Written as a goal
(`prove!(f(args) === unfold!(f(args)))`, a signature, or a `rewrite f(args)
=> unfold!(f(args));` whose proof is a hole; `logic.rewrite.limits` applies
to `u` after expansion) it gives an ordinary proof
value: it may be bound, passed, returned, reversed with `sym` or composed
through the existing equality lemmas, and leaves a block under the ordinary
scope and signature rules without body-access authority. Obtaining or
retaining it does not change logical comparison, open another application,
or introduce an automatic equality-rewrite search. Ordinary proof-hole rules
remain unchanged, including linear arithmetic's treatment of equal atoms
under `logic.eq.use`. Ordinary beta, let and match reduction remains
available, but calls introduced by the expanded body stay opaque until
separately opened. An equation concerns its captured argument versions.
No wildcard, recursive reveal or implicit source body opening is introduced
by `compute`, `linear`, proof holes or conversion: a goal is proved through
a body only where `unfold!` names it.

r[logic.unfold.open]
A proof whose type is `P` is accepted where `Q` is expected when `P` and
`Q` are equal up to written unfolding (`logic.unfold.scope`): opening
replaces an application by its unfolding, folding the reverse (U2). Only
an `unfold!` written in the current declaration's own source licenses this:
in its body, or in its own signature while its body is checked. Each such
`unfold!` passes the access rules where it is written. An expanded signature
of another declaration carries no `unfold!` (`logic.unfold.signature`), so
passing a proof to or from a callee opens nothing for the caller.
The kernel checks the result: in the chapter 13 core the two types are
definitionally equal, so it accepts the proof by conversion; where bodies
are sealed, elaboration inserts a rewrite along the definition's
equation. The access rule is enforced before the kernel, by type checking
and elaboration. Neither the search nor any
other conversion opens or folds an application that no written `unfold!`
names.

r[logic.unfold.signature]
An `unfold!` may be written in a declaration's signature: parameter types
(proof parameters included), `needs`, `gives`, a logic fn's result type,
and an implementation member's restated signature
(`gen.trait.contract.restate`). It is checked with the access rules in the
declaration's own context, with the declaration's earlier parameters and
`needs` in scope for the opened call's obligations, and expanded once there.
A trait's own member signatures have no implementation context
(`logic.unfold.defaults`), so they cannot open an implementation's member.
The expanded signature, with no `unfold!` left in it, is the declaration's
signature for every other use: callers, the restate comparison, other
modules and other packages. A caller thereby sees the opened body without
access to open it itself. Calls inside an expanded body stay calls unless
the signature opens them with a nested `unfold!`. Declarations are checked
in an order where each signature follows the bodies it opens and each body
follows the signatures of the declarations it uses; a cycle in that order
is an error at the `unfold!` that closes it.

r[logic.unfold.checked]
Only a supplied, already checked pure logical definition can be opened. Runtime
functions, permission steps, bodyless trusted declarations and incomplete bodies
cannot be opened. Definition typing, existing logical totality and all evidence
dependencies are checked before its equation is available; neither a law nor a
witness may assume itself through an opening, helper or dependency cycle. An
opening equation is derived from the checked definition, never trusted as an
assertion. Existing permitted logical recursion retains its totality obligations.

r[logic.unfold.dependencies]
An explicit opening records a proof dependency on the exact supplied definition
and its checked instantiated equation. Changes to that body invalidate proofs
which used it, including in descendant contexts, and any subsequent
body-dependent proofs. Calls using only unchanged declared signatures and laws
do not acquire body dependencies. A signature that writes `unfold!`
(`logic.unfold.signature`) is its expansion: the declaration depends on
each opened body, its interface and fingerprint are those of the expanded
signature, and a change to an opened body is a change to that signature
for every user, in other packages too. Ancestry exists only within one resolved
module tree, never across crates/compilation units or packages; no opening
authorizes importing an external compilation unit's bodies for checking. Opening and its proof
certificate erase, introducing no runtime storage, branch or dictionary slot.

r[logic.unfold.diagnostic]
An unauthorized opening is diagnosed at `unfold!`, with the named callee, the
opening's context, the definition's owner/asset and the failed requirement:
ordinary visibility, mismatched receiver or module ancestry, abstract dispatch, inherited
default, non-pure/non-logical body or unavailable checked definition. Where
appropriate the diagnostic suggests using a declared lemma, supplying an
explicit implementation, or moving the proof to the authorized context. It
never suggests bypassing field privacy or treats an access error as a failed
arithmetic proof. An ordinary proof without an explicit unfolding equation uses the opaque signature;
if that is insufficient, its diagnostic identifies the opaque call.
