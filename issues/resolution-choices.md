# Choices name resolution made where the specification is silent

- **Kind:** decision
- **Status:** closed
- **Closed by:** Owner decisions N1-N16, recorded below on 2026-12-01
- **Rules:** `mod.module`, `mod.vis.signature`, `mod.import.forms`, `mod.coherence`

## Question

Name resolution implements chapter 16. Where the chapter does not say, it
chose. [compiler/crates/resolve/RESOLUTION.md](../compiler/crates/resolve/RESOLUTION.md)
lists twelve choices. These are the ones most likely to matter:

1. **Two file-private declarations with one name, in two files of one
   module.** `mod.module` says the files of a module "share one
   namespace". The resolver allows the two, since no file can see both. The
   other reading makes adding a private helper to one file able to break
   another file.
2. **What `mod.vis.signature` covers.** It speaks of types. The resolver
   checks types, interfaces, propositions and permissions. It does not
   check a private function named in a public contract, though a caller
   then reads a contract it cannot look into. It does not check methods,
   since the chapter does not say how visible a method is when nothing is
   written.
3. **Where an `impl` block with no interface may be written.**
   `mod.method.own` says a type's own methods are those of its `impl`
   blocks, and `mod.coherence` speaks only of implementations of
   interfaces. The resolver lets an `impl Type { .. }` be written in any
   module. Rust requires the type's crate.
4. **Bare names in patterns.** A bare name that is a constant, a static or
   `None` is matched against; any other is bound. A variant of a
   program's own enum is written with its enum.
5. **What an import clashes with.** `mod.import.clash` makes an import an
   error if its name is "already declared in the module". The resolver
   counts only the declarations the importing file can see: a private
   helper in another file of the module does not stop the import, by the
   same reasoning as 1. The literal reading would. Importing a
   declaration of the file's own module is not a clash either.

## Options

For each: confirm the choice, or say otherwise and the resolver changes
with a test that fails today.

## Accepted namespace direction (N1)

Resolve type names and value names in separate namespaces. Within the
namespace required by a use, lexical shadowing selects the nearest binding;
an unsuitable binding does not cause lookup to retry an outer binding.
A local value named `Size` can coexist with a type named `Size`. A local
integer named `count` hides a function named `count` in a call, so that call
is a type error.

Runtime versus logical use is a separate distinction: in `Ref<k, T>`,
`T` is a type name and `k` is a logical value name. This decision does not
put every identifier appearing inside a type into the type namespace.

N2-N16 below settle the reviewed declaration, constructor, import and
shadowing details. N1 alone was not a blanket acceptance of the choices
in RESOLUTION.md. Reconcile the specification and implementations against
the complete decisions, with their stated scope boundaries.

## Accepted visibility-aware collisions (N2)

Within each namespace, two declarations of the same module clash only if
some file can see both. Two file-private helpers with the same name in
different files may coexist; each file resolves its own helper. Widening
one helper to `pub(mod)` makes that pair a collision, rather than silently
choosing between the two visible declarations.

An import is checked against declarations visible to its importing file
and against that file's other imports, in the namespace it introduces.
A file-private declaration in another file does not block the import.
This settles the visibility boundary of choices 1 and 5 above (choices 2
and 12 in RESOLUTION.md). N10 below settles the identical-declaration
case: it is a clash as well.

At section reconciliation, qualify `mod.module`'s shared-namespace and
file-independence wording for file-private declarations and align
`mod.import.clash`. Add cases for disjoint private helpers, widened
visibility and imports colliding with visible versus hidden declarations
in each namespace. Record only during the interactive review; specification,
Lean/Rust, litmus and generated-index changes wait until the section ends.

## Accepted visibility of exposed signature dependencies (N3)

An exposed signature or contract may name only declarations visible
wherever that part of the API is visible. This covers types, interfaces,
propositions and permissions as well as functions and constants in types,
bounds and `needs`/`gives`. A `pub(pkg)` API may depend on package-visible
declarations; a `pub` API requires public dependencies. A private logical
helper may be made equally visible or the public contract may be restated
using visible names. Publishing a logical function's declaration does not
expose its body: `logic.fn.opaque` still applies, and outside clients learn
its properties only through exposed contracts and lemmas.

The rule is general, not specific to functions. A visible struct field's
type and its logical dependencies must satisfy the field's own visibility.
For example, `pub field: Hidden` is invalid when `Hidden` is file-private,
while a private field of type `Hidden` in a public struct is allowed.
Likewise, a public proof field cannot expose a type that names a private
predicate or an inaccessible sibling field. Private fields and function
bodies do not become public just because their containing item is public;
their representation metadata does not grant source-level visibility.

Apply the same signature rule to methods and exposed type/associated
declarations. N4 below settles method visibility and the visibility of
interface-associated types. At section end,
reconcile `mod.vis.signature`, both name-resolution implementations and
the relevant type checks, and add accepted/rejected examples at file,
module, package and public visibility. No implementation change or check
is claimed by this decision record.

## Accepted method and interface-member visibility (N4)

Ordinary methods in `impl Type` default to file-private visibility.
`pub(mod)`, `pub(pkg)` and `pub` explicitly widen their visibility, as for
ordinary functions. A public type does not automatically publish its
ordinary methods.

Interface members inherit the interface's visibility: runtime methods,
logical methods and laws, default methods, and associated types. Neither
an interface member nor its implementation accepts an independent
visibility modifier. The implementation's file does not restrict the
interface operation's visibility; a default body does not make a member
private. Interface implementations supply the interface's declared
members, not additional private helpers. Helpers belong in ordinary
implementations or other declarations outside the interface member list.

N3 applies to every exposed member signature and contract. Visibility
does not waive import, method-lookup, type or contract requirements.
This follows the distinction between inherent and trait members in Rust,
with Proverb's existing file-private boundary for ordinary declarations
rather than Rust's module-and-descendants privacy boundary.

At section end, reconcile the visibility and interface rules, the Rust
resolver/type checker and their Lean references, diagnostics and litmus.
Cover public and restricted interfaces, required/default/logical members,
associated types, implementation files distinct from interface files,
private ordinary helpers, rejected member visibility modifiers, and N3's
signature-dependency checks. Recording this choice does not implement it.

## Accepted placement of ordinary implementations (N5)

An ordinary `impl Type` for a user-defined type may be written in any
module of the package that defines the type, but not in another package.
This permits splitting a type's methods across modules while leaving its
own-method API under the defining package's control. An implementation
does not gain privileged access to fields: file-private fields still
require access from their declaring file, and wider visibility follows
the field's declaration.

Code in another package can use an interface it owns, a wrapper type, or
a free function, subject to their existing rules. This decision concerns
ordinary implementations only; it does not widen the module-based rule
for interface implementations or the `std::prim` restriction for primitive
types' own methods.

At section end, update the specification, the Rust resolver and Lean
reference, and add accepted/rejected cases for same-file, same-module,
same-package/different-module and different-package implementations.
Include field privacy across implementation files and ensure aliases do
not change which package defines the underlying type.

### Existing checker support and gaps

Both the Rust resolver and `lean/Reference/Resolve.lean` already model
packages, modules, files, declaration ownership and the four visibility
levels. Rust already checks interface-implementation location and
primitive inherent implementations; the new user-defined-type package
restriction has not been implemented. Lean's resolver comparison does not
yet cover P0105-P0107 or P0109, including exposed-signature checks and
implementation placement. Rust's type checker checks field/method
visibility, but P0204 is absent from the Lean type comparison's covered
codes. Section reconciliation must extend the relevant Lean checks and
comparison coverage together with Rust, rather than treating an existing
successful comparison as validation of these missing checks.

The Lean/Rust core models carry resolved declarations and foreign linkage,
not the source package/module/file visibility structure. Core acceptance
therefore does not establish source visibility or name-resolution
correctness; those rules are checked in the frontend and compared with
its separate Lean references. The comparison is testing, not a proof of
complete source-to-core preservation.

## Accepted bare-name pattern resolution (N6)

Resolve a bare pattern name in the value namespace using N1's lookup
order. If it resolves to a constant or an in-scope variant with no payload,
it matches that value or variant. If it resolves to a constructor that
requires a payload, omitting the payload is an error: bare `Some` must not
silently become a catch-all binding. A static used as a pattern is an
error, not a constant pattern or a new binding.

Ordinary names introduce fresh bindings. In particular, a name that
resolves to an existing local binds a new local; it does not compare the
scrutinee with the old local's value. Lookup does not search past that
local for a hidden constant. Once a name resolves to a constant or
constructor, a type mismatch is an error, never a reason to reinterpret
the name as a binding.

Do not infer an unqualified variant name from the scrutinee's type.
User-defined variants remain qualified unless separately brought into
scope; this decision does not itself add a form of variant import. The
rule follows the distinction between bindings, constant patterns and
constructor patterns, rather than granting special treatment to the
spelling `None`. It changes compile-time resolution and introduces no
runtime bookkeeping. Which constant types are admissible in patterns
remains a type-checking question, not an implicit acceptance of every
constant as a well-typed pattern.

At section end, reconcile the pattern specification, Rust and Lean
resolution/type-checking boundaries and litmus. Cover constants versus
ordinary bindings, missing constructor payloads, static rejection,
nearest-local shadowing, type errors without binding fallback, and
qualified versus in-scope variants. Record only during this review;
implementation and validation remain deferred.

## Accepted scope of block declarations (N7)

A named declaration inside a block is in scope throughout that block,
including text before its definition. Nested function and type declarations
therefore support forward references; mutually recursive declarations do
not require a separate forward-declaration mechanism. Lookup still follows
N1's namespace and shadowing rules. A declaration later in a block can hide
an outer declaration in earlier lines of that block.

Ordinary `let` bindings remain sequential: a new binding is in scope only
after its initializer, not within it or in earlier statements. An earlier
use may resolve to an outer binding, but never to the later `let` binding.
This is a rule about name scope, not reordered execution or initialization;
runtime statements retain their written order. It does not by itself
authorize captures by nested declarations or change which declarations
are permitted inside a block.

At section end, state the distinction in the specification and align the
Rust/Lean frontend checks and litmus. Cover a helper called before its
definition, mutually referring declarations, a nested declaration hiding
an outer name before its definition, and rejected references to later
`let` bindings, alongside initializers that refer to an existing outer
binding. Only the decision is recorded during the interactive review.

## Accepted scope of generic and value parameters (N8)

All generic parameters are in scope throughout their generic parameter
list, so a bound may mention a parameter declared later in that list.
For example, `T: Related<U>` may precede the declaration of `U`. Bounds
may refer to each other's parameters without reordering declarations;
ordinary type-checking and well-formedness requirements still apply.
This settles name visibility, not the validity of every recursive type
or constraint. Resolve each use in the namespace required by N1.

Ordinary function parameters remain sequential: a parameter's type may
mention earlier parameters, not later ones. For example, in
`logic fn positive(n: Nat, ok: @(n > 0)) -> Nat`, `ok` can mention `n`;
reversing those parameters does not put the later `n` in scope. Existing
outer names remain subject to ordinary lookup. Struct field types retain
the same earlier-field boundary already specified by
`types.struct.dependent`.

At section end, state these scope rules and align the Rust/Lean frontend
checks and litmus. Include later generic names in bounds, mutually
referring bounds where well-formed, correct type/value namespace lookup,
accepted references to earlier value parameters, rejected references to
later ones, and preservation of dependent-field ordering. Collecting
generic names before resolving bounds requires no runtime bookkeeping.
Only this decision is recorded now; implementation remains deferred.

## Accepted scope of contract and result names (N9)

A named `needs` entry is visible to subsequent entries in that clause,
to `gives`, and to the function body. It names incoming evidence or a
permission supplied by the caller, subject to the entry's mode and the
ordinary proof and ownership rules.

Named results describe the returned values, rather than introducing
implicit local variables in the body. They are visible in `gives` and
in later result types where the dependent-result rules allow it. Preserve
`fn.result.logical`'s earlier-result dependency; do not reduce all result
name scope to the `gives` clause alone.

A named `gives` entry is visible to subsequent entries in that clause,
but not to `needs` or the body. Each name enters its clause's scope after
its own entry, not within its own type or in earlier entries. Output names
do not create implicitly assignable body variables. The body may introduce
explicit locals and return their values, proofs or permissions in the
ordinary way.

For example, a function with `needs(h: @(n > 0))` and
`gives(g: @(r > 0))`, returning `(r: u32)`, may return `n # h`;
the outgoing name `g` is not available in the body to prove its own
promise. Name visibility in a postcondition does not discharge that
postcondition: every outgoing proof and permission must still be
established or supplied when returning.

At section end, reconcile the specification, Rust/Lean frontend checks
and litmus. Cover incoming names in later contract entries and the body,
outgoing names confined to later postcondition entries, named result
scope including dependent result types, rejected uses of future output
names in preconditions or bodies, and rejection of self-supporting output
proofs. Record only now; implementation and validation remain deferred.

## Accepted duplicate-import rule (N10)

An explicit import that introduces an already-bound name in the same
namespace is an error under N2's visibility boundary, even if both bindings
refer to the identical declaration. This rejects both a repeated import
in one file and an import of a declaration already visible from that
file's own module under the same name. There is no identical-declaration
exception to an import collision.

N1's separate namespaces and N2's visibility-aware collision rules still
apply. Different declarations competing for the same name in the same
namespace remain errors. An explicit import may shadow an implicit
prelude name; the prelude does not count as an earlier explicit binding
for this rule. Imports remain file-local, so this does not make imports
in different files collide with each other.

The duplicate-import diagnostic should identify the original binding and
suggest removing the redundant import when it names the same declaration.
At section end, reconcile the specification and both frontend references,
remove the resolver's own-module identical-item exception, and add litmus
and diagnostic cases for repeated imports, redundant own-module imports,
namespace/visibility boundaries and explicit prelude shadowing. This is
entirely a compile-time rule. Record only during the interactive review;
implementation and validation remain deferred.

## Accepted explicit imports and aliases (N11)

Imports introduce only the names explicitly selected. A selective import
such as `import x::y::{z};` introduces `z`, not the containing module `y`.
Import the module separately when both forms of access are wanted, for
example `import x::y as m;` together with `import x::y::{z};`.

Support aliases for individual imported modules and declarations:

```
import x::y::z as name;
import x::y::{z, a as something};
```

The first form imports the module or declaration at `x::y::z` under the
local name `name`. Without `as`, a single-path import uses the final
component's name. The second form imports `z` unchanged and `a` under
the local name `something`. An alias introduces its replacement name,
not an additional binding of the original name. Aliases within a braces
list apply to the individual entry immediately before `as`.

Reject an alias after a whole braces list, such as
`import x::y::{z} as m;`. It must not retain the current interpretation
that silently adds a module alias alongside the selected members. The
owner's requested per-entry aliases extend the initial N11 proposal,
which had treated those as a separate feature.

Aliases are file-local names for existing entities, preserving their
namespace, declaration identity, defining module/package and visibility.
N2 and N10 check collisions using the names actually introduced; different
aliases for one entity do not collide solely because they name it.
Aliasing does not re-export a declaration or grant access to a private one.

Today the parser accepts only plain names inside braces, and the resolver
treats every segment of a single-path import as a module. At section end,
extend the syntax and resolution rules and their Rust/Lean implementations
for direct declaration imports and per-entry aliases, and reject the old
whole-list alias form. Add litmus and diagnostics for selected names only,
module-plus-member imports, each alias form, alias collisions and privacy.
Record only now; all specification and implementation work remains
deferred to section completion.

## Accepted namespace for modules and module aliases (N12)

Module names and module aliases belong to the type namespace. They may
coexist with value bindings of the same spelling, but collide with type
names according to N2's visibility boundary and the ordinary same-scope
collision rules. N11's module aliases follow this rule just as other
module names do; N10 still applies to duplicate explicit imports.

For example, after `import app::io;`, a local `let io = 7;` does not
prevent `io::flush()` from resolving through the module. A bare value
expression `io` resolves to the local, whereas the module/type prefix of
the qualified path is resolved in the type namespace. Conversely,
`import app::settings as Config;` conflicts with a visible same-scope
type declaration `struct Config { value: u32 }`.

Membership in the type namespace is a name-resolution classification,
not permission to use a module as a data type. N1's nearest-binding rule
applies within the namespace selected by the use; an unsuitable type
namespace binding does not trigger fallback to another module or type.

At section end, reconcile the namespace and qualified-path rules, both
frontend implementations and litmus. Include modules coexisting with
local values, module aliases colliding with visible types, nearest type
namespace shadowing without fallback, and rejection of modules used as
data types. Record only now; implementation remains deferred.

## Accepted namespace for named-field struct construction (N13)

A named-field struct introduces its name in the type namespace only; it
does not also reserve that spelling in the value namespace. Brace
construction and named-field struct patterns resolve the struct path in
the type namespace. For example, `struct Point { x: u32 }` and
`fn Point(x: u32) -> Point { Point { x } }` may coexist subject to the
ordinary namespace and visibility rules.

A local value named `Point` does not hide the type in `Point { x: 3 }`.
In contrast, `Point(3)` is a value-namespace call: a nearest integer
binding named `Point` makes it an error, with no retry of an outer
function. Construction and destructuring still enforce field visibility,
type correctness, ownership and proof obligations.

Enum constructors such as `Some` remain value-namespace names, as in N6.
This decision addresses named-field structs; it does not introduce tuple
structs or settle additional implicit constructor behavior for other
struct forms.

At section end, reconcile the specification and both frontend
implementations, and add cases for same-named structs and functions,
construction and patterns under value shadowing, calls failing without
fallback, and preserved field-access checks. Only the decision is
recorded now; implementation remains deferred.

## Accepted imports across namespaces (N14)

An import brings in all bindings of its target name that are visible to
the importing file across the type and value namespaces. An alias applies
to each imported binding. For example, if `app::geometry` exposes both a
named-field struct `Point` and a function `Point`, then
`import app::geometry::{Point as P};` introduces the struct as `P` in the
type namespace and the function as `P` in the value namespace. In
`fn make() -> P { P(3) }`, the two uses select their respective namespaces.
This applies equally to N11's single-path and selective import forms.

Visibility is checked for each binding. A public type can be imported
even when the same-spelled function is private; only the type is brought
into scope in that case. An import with no accessible target still fails
under the ordinary unresolved-name or visibility rules.

Check collisions independently in every namespace introduced, preserving
N2 and N10. A collision in either namespace makes the import an error;
do not silently omit a conflicting binding to make it succeed. Adding a
new visible declaration under the same spelling in another namespace can
therefore introduce an import collision downstream. Module qualification
remains available when unqualified bindings are unwanted.

At section end, reconcile import rules, the Rust/Lean frontend models and
litmus. Cover imports and aliases bringing both bindings, visibility
differing between namespaces, a collision in either namespace, no
accessible target, and namespace-specific uses after import. Record only
now; specification and implementation work remains deferred.

## Accepted uniqueness within binding groups (N15)

Every generic parameter in one generic parameter list must have a unique
spelling, across type, const and logical parameters. For example,
`struct Buffer<N, const N: usize> { data: [N; N] }` is rejected even
though type and length uses could select different namespaces. Write
distinct names, such as `Buffer<T, const N: usize>` with field type
`[T; N]`. This is a naming restriction on one parameter list; it does not
merge N1's type and value namespaces elsewhere.

Names also may not repeat within one ordinary function parameter list
or one pattern. For example, `let (x, x) = pair;` is a duplicate-binding
error, not an equality test or successive shadowing. Successive `let`
statements may still shadow earlier locals, preserving N6's fresh-binding
interpretation and N7's sequential scope and initializer behavior.

At section end, state these binding-group rules and preserve them while
splitting the frontend namespaces. Cover same-kind and mixed-kind generic
duplicates, unique mutually referring generics under N8, duplicate
ordinary parameters and pattern bindings, and allowed successive local
shadowing. Align Rust and Lean checks and diagnostics with litmus. This
is a compile-time naming rule; only the decision is recorded now.

## Accepted source of package import names (N16)

A normal package's source-level import name is declared in its manifest,
not inferred from the checkout directory's basename. Moving a package
declared as `net` from `/work/net` to `/tmp/net_copy` preserves imports
such as `import net::http;`. Directories within the package still define
module paths, so moving source between those directories remains a
module change.

Normal package builds reject missing or invalid package-naming metadata;
they do not silently fall back to the directory name. Test harnesses may
continue to supply explicit package names directly to the frontend, as
the current in-memory `PackageSource` interface permits.

Start with a minimal manifest containing the package name. Dependency
resolution, versioning and registry design remain separate packaging
work; this decision does not specify those features or the full manifest
format. Package naming does not replace declaration identity or grant
visibility through a physical directory rename.

At section end, reconcile `mod.package`, the package loader and frontend
input contract, Rust/Lean checks and fixtures. Include a package relocated
without changing its import name, normal builds rejected for absent or
invalid metadata, and module paths changing when internal directories
change. Record the accepted semantics now; implementation follows the
specification PR.

## Section completion and reconciliation

N1-N16 settle the twelve choices originally listed in RESOLUTION.md and
the namespace/import refinements raised during this review. Closing this
decision issue records those answers, not implementation or validation.

Prepare the specification, design/litmus updates and generated indexes
as one amended commit and open a design PR. Then reconcile the entire
affected Rust/Lean frontend and compiler pipeline in a separate build PR,
including comparison coverage for previously omitted checks. Preserve
the recorded boundaries: unsolved packaging features, additional struct
forms and pattern-type admissibility are not implicitly decided here.
The owner requested this reconciliation as background work while the
foreground review moves to type checking. Neither PR may be merged or
pushed to main by the agent.

## Log

### 2026-11-30, name resolution

Raised with the resolver, which had to choose.

### 2026-11-30, the compiler reads the prelude from `std`

On 3, `mod.std.builtin` now answers for the primitive types: an `impl`
block with no interface for one is written only in `std::prim`, reported
as P0109. For any other type the choice stands. On 4, `None` is now the
variant of the standard library's `Option` that the prelude names; the
choice is unchanged.

### 2026-11-30, the Lean reference for name resolution

Written from chapter 16 and these choices, and compared with the
resolver. The comparison found the resolver matching a bare name in a
pattern against a constant that a parameter of the same name hides,
against choice 1; it now binds. It also found 5, which the resolver chose
without listing it; it is listed now, as choice 12 of RESOLUTION.md.

### 2026-12-01, owner, namespace review

Accepted separate type and value namespaces with lexical lookup within
each, following the Rust approach as the general design preference. The
remaining name-binding questions wait while the accepted core-semantics
specification and compiler work are completed.

### 2026-12-01, owner, name-binding review (N2)

Accepted approach B: same-namespace declarations clash only where both
are visible, and imports use the same visibility boundary. Two invisible
file-private helpers in different files do not conflict; making one
module-visible exposes a collision in the other file. Preserve N1's
separate type/value namespaces. Rebased the local decision branch on the
merged core implementation and kept the section in one amended commit.

### 2026-12-01, owner, name-binding review (N3)

Accepted approach A: dependencies of exposed signatures and contracts
must be equally visible. The owner asked whether this also applies to
other declarations, particularly public struct fields; the general rule
applies to each exposed field's type and logical dependencies while
preserving private representation fields. Recorded the acceptance and
scope clarification in the existing single local section commit; all
specification and pipeline work remains deferred to section completion.

### 2026-12-01, owner, name-binding review (N4)

Accepted approach B after comparison with Rust: ordinary methods default
to file-private; interface members and their implementations inherit the
interface's visibility without independent modifiers. Default methods,
logical laws and associated types follow the interface rule. Preserve
Proverb's existing privacy scopes and N3's exposed-signature checks.
Record only and amend the section's single local commit.

### 2026-12-01, owner, name-binding review (N5)

Accepted approach B: ordinary implementations of user-defined types may
be anywhere in the defining package, with no special access to private
fields. The owner asked whether Lean/Rust already understand packages
and modules. Inspected both frontend representations and recorded their
existing visibility support, missing comparison coverage, and distinction
from the core checkers. Only the decision record changes now; implementation
and validation remain deferred to the end of the section.

### 2026-12-01, owner, name-binding review (N6)

Accepted approach B: constants and in-scope payload-free variants match;
missing constructor payloads and statics used as patterns are errors;
ordinary names bind. Preserve nearest value-namespace lookup, fresh
bindings when an existing local is found, no fallback after a constant or
constructor type error, and no variant lookup inferred from the
scrutinee's type. Record the decision in the single amended local section
commit; defer specification, Rust/Lean and litmus changes.

### 2026-12-01, owner, name-binding review (N7)

Accepted approach A: named declarations have whole-block scope, while
`let` bindings begin after their initializer. Forward references do not
reorder execution or initialization. Record this in the existing single
local section commit; specification and implementation work remains
deferred until the section is complete.

### 2026-12-01, owner, name-binding review (N8)

Accepted approach A: generic parameters are visible throughout the
generic list, including in earlier bounds. Ordinary function parameter
types remain dependent on earlier parameters only, preserving the
existing earlier-field rule for structs. Name visibility does not waive
type well-formedness checks. Record in the single amended local section
commit and defer specification, Rust/Lean and litmus work.

### 2026-12-01, owner, name-binding review (N9)

Accepted approach A: incoming contract names are available to later
contract entries and the body; output names describe results and
postconditions, without creating body variables. Preserve dependent
result scope and require outgoing proofs and permissions to be supplied
independently of their contract names. Record in the single amended local
section commit; defer specification, Rust/Lean and litmus work.

### 2026-12-01, owner, name-binding review (N10)

Accepted approach A: duplicate explicit imports and redundant imports of
the same already-visible own-module declaration are errors. Preserve
separate namespaces, visibility-aware collisions and explicit shadowing
of prelude names. Record in the single amended local section commit;
specification, Rust/Lean and litmus work remains deferred.

### 2026-12-01, owner, name-binding review (N11)

Accepted approach B: selective imports introduce only selected names,
and importing their module is a separate statement. The owner also
requested `import x::y::z as name` and
`import x::y::{z, a as something}`. Record direct module/declaration
imports and per-entry aliases as part of this decision, preserving the
rejection of an alias after the whole braces list. Keep the single local
section commit and defer specification, Rust/Lean and litmus work.

### 2026-12-01, owner, name-binding review (N12)

Accepted approach A: module names and module aliases share the type
namespace, following the Rust direction. Value bindings may coexist;
visible same-scope types collide. Qualified module/type prefixes resolve
in the type namespace without treating modules as data types. Record in
the single amended local section commit and defer implementation.

### 2026-12-01, owner, name-binding review (N13)

Accepted approach A: named-field structs bind only the type namespace;
brace construction and struct patterns use that namespace, while calls
use the value namespace. A struct and function may share a spelling.
Preserve N1's shadowing/no-fallback rules and N6's enum-constructor
classification. Record in the single amended local section commit and
defer specification, Rust/Lean and litmus work.

### 2026-12-01, owner, name-binding review (N14)

Accepted approach A: import every visible binding of the selected name
across namespaces, applying an alias to each. Private bindings are not
imported, and a collision in either namespace is an error rather than a
reason to omit that binding. Record in the single amended local section
commit and defer specification, Rust/Lean and litmus work.

### 2026-12-01, owner, name-binding review (N15)

Accepted approach A: generic parameter spellings are unique across the
whole list, including type, const and logical parameters. Retain
duplicate-name errors within ordinary parameter lists and individual
patterns, and allow successive `let` shadowing. Record in the single
amended local section commit; specification, Rust/Lean and litmus work
remains deferred.

### 2026-12-01, owner, name-binding review (N16) and section completion

Accepted approach B: normal packages declare their import name in a
manifest, independent of checkout directory names, and missing or invalid
naming metadata is an error. Test harnesses may supply explicit names.
The resolver's original choice list is now settled. Close the decision
issue and retain the single amended section commit. Proceed with the
previously requested background specification PR and separate compiler
pipeline reconciliation while foreground discussion moves to type
checking; no implementation or validation is claimed by this record.
