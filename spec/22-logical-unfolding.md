# 22. Explicit logical unfolding

**Proposed by RFC 0008.** The owner authorized implementation in PR #59
assuming this design will be accepted, and selected proof-producing expressions.
This chapter states the design; it does not claim complete implementation.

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
`unfold!(f(args))` is a built-in logical expression whose value is a proof of
`f(args) === body(args)`, where `body(args)` is one instantiated outer layer of
the selected definition. Its callee is a declaration path or a method that
ordinary resolution selects as one named pure logical declaration, including
import aliases; an indirect function-value call supplies no openable declaration.
It first checks the call's ordinary argument types, bounds, needs and other
declared obligations; context access discharges none of them. Full type and
logical arguments and captured versions of value arguments are retained.
The equation uses logical equality at the result type, including when that
result type is Prop; it does not prove the returned proposition true. Obtaining
it does not execute a runtime call or consume a permission. The `!` and
parentheses are required built-in syntax, not an invocation of a user macro.
There is no statement form with an implicit rewriting effect.

r[logic.unfold.scope]
An unfolding result is an ordinary proof value: it may be bound, passed,
returned, reversed or composed through the existing equality lemmas. Obtaining
or retaining it does not change logical comparison, open another application,
or introduce an automatic equality-rewrite search. Ordinary proof-hole rules
remain unchanged, including linear arithmetic's treatment of equal atoms under
`logic.eq.use`. Explicit rewriting uses
`rewrite t => u using e;` under `logic.rewrite`, including a direct
`unfold!(f(args))` as `e`. That rewrite ends with its enclosing block; a proof
value may leave the block under the ordinary scope and signature rules and
remains usable without body-access authority. Reversing the equation with `sym`
provides folding; there is no separate fold primitive. Ordinary beta, let and
match reduction remains available, but calls introduced by the expanded body
stay opaque until separately opened. An equation concerns its captured argument
versions; relationships to other arguments or captures require ordinary
explicit equality reasoning. No wildcard, recursive reveal or implicit source
body opening is introduced by `compute`, `linear`, proof holes or conversion.

r[logic.unfold.checked]
Only a supplied, already checked pure logical definition can be opened. Runtime
functions, resource steps, bodyless trusted declarations and incomplete bodies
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
opening's context, the definition's owner/location and the failed requirement:
ordinary visibility, mismatched receiver or module ancestry, abstract dispatch, inherited
default, non-pure/non-logical body or unavailable checked definition. Where
appropriate the diagnostic suggests using a declared lemma, supplying an
explicit implementation, or moving the proof to the authorized context. It
never suggests bypassing field privacy or treats an access error as a failed
arithmetic proof. An ordinary proof without an explicit unfolding equation uses the opaque signature;
if that is insufficient, its diagnostic identifies the opaque call.
