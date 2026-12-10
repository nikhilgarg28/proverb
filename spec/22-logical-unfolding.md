# 22. Explicit logical unfolding

**Proposed by RFC 0008.** The owner authorized implementation in PR #59
assuming this design will be accepted, and selected proof-producing expressions.
This chapter states the design; it does not claim complete implementation.
**RFC 0046 (proposed)** revises `logic.unfold.application`,
`logic.unfold.scope` and `logic.unfold.privacy`, and adds
`logic.unfold.open` and `logic.unfold.signature`: `unfold!` names a body
rather than proving an equation.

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
positions. The `!` and parentheses are required built-in syntax, not an
invocation of a user macro.

r[logic.unfold.scope]
The equation `f(args) === unfold!(f(args))` holds by reflexivity: a goal of
that form, or its reverse, is proved by a hole, and the kernel checks the
reflexivity by unfolding the definition. Written as a goal
(`prove!(f(args) === unfold!(f(args)))`, a signature, or a `rewrite f(args)
=> unfold!(f(args));` whose proof is a hole) it gives an ordinary proof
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
A proof whose type is `P` is accepted where `Q` is expected when `Q` is
obtained from `P` by replacing applications `f(args)` with
`unfold!(f(args))` (opening), or the reverse (folding), and every such
`unfold!` is written in the source of `P` or of `Q` and passes the access
rules for that application. Elaboration inserts the rewrite along the
reflexive equation of `logic.unfold.scope`; the resulting proof term is
explicit and checked by the kernel. Neither the search nor any other
conversion opens or folds an application that no written `unfold!` names.

r[logic.unfold.signature]
An `unfold!` may be written in a declaration's signature: its `needs`,
`gives`, a logic fn's result type, or an implementation member's restated
signature (`gen.trait.contract.restate`). It is checked with the access
rules in the declaration's own context, and expanded once there. The
expanded signature is the declaration's signature for every other use:
callers, the restate comparison, other modules and other packages. A caller
thereby sees the opened body without access to open it itself. The opened
definitions must be checked before the signature, and a signature may not
open its own declaration directly or through the bodies it opens. Calls
inside an expanded body stay calls unless the signature opens them with a
nested `unfold!`. The signature depends on each body it opens
(`logic.unfold.dependencies`).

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
do not acquire body dependencies. Ancestry exists only within one resolved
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
