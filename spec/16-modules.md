# 16. Modules, crates and packages

[RFC 0006](../design/rfcs/0006-code-organization.md) defines these rules. The
compiler migration is tracked in [the implementation task](../issues/code-organization-build.md).

## Units

r[mod.module]
A module is a logical namespace declared by `mod`, inline or in a source
file. Each crate has a root module. Declarations and imports belong to that
module, not to a physical file shared by several modules. A module has one
definition; source directories alone introduce no names.

r[mod.names.collision]
Two declarations or named imports with the same name in the same scope and
namespace conflict, even if both are private or both select the same item.
Distinct child modules may have same-named private declarations. Inactive
configuration branches contribute no declarations or collisions.

r[mod.package]
A package is the manifest and versioned distribution unit. It contains at
most one library crate and zero or more executable crates, including test
crates. A crate is one rooted module tree and an identity/visibility/link
boundary, not the indivisible unit of checking or code generation.

r[mod.package.name]
A package's source name comes from its manifest, independently of checkout
location. A library crate's dependency alias is resolved through that
manifest; `crate::` always names the current crate. Crates in one package
have distinct identities. Moving a checkout changes neither identity nor
paths; changing a declaration's logical parent changes its defining path.

r[mod.no-declaration]
`mod name { items }` defines an inline child module. `mod name;` loads
exactly one of `name.prvb` and `name/mod.prvb` in the parent's child-module
directory. Both existing, or neither existing for an active declaration,
is an error. For a root or `mod.prvb`, children are relative to its directory;
for `a.prvb`, children are relative to `a/`; an inline child adds its name
to that directory. A path attribute overrides source selection under mod.path;
there is no implicit directory inclusion. An undeclared source file is not part
of the program.

r[mod.path]
`#[path = "relative/path.prvb"] mod name;` selects that file instead of either
conventional candidate. The attribute contains one string literal. Outside inline
modules its base is the directory of the containing source file, including when
that file is not mod.prvb. Inside inline modules without path overrides, use the
containing file's child-module directory plus the inline module components.
`#[path = "directory"] mod name { ... }` replaces that inline module's directory
component: at file scope resolve it against the source file's directory, and when
nested in an inline module against that module's directory. Children then resolve
within the resulting directory. A path-loaded file's ordinary children use its
containing directory (the explicit path has supplied the source location).
The path changes neither the declared module name nor privacy or declaration
identity. Missing selected files are errors; do not fall back to conventional
candidates. Inactive cfg declarations load no file. All selected files remain
subject to pkg.source, including normalized parent paths and symlinks. Reusing a
source file under distinct module declarations creates distinct declarations,
not an alias; recursive file inclusion is an error.

## Names and scopes

r[mod.names.namespace]
Type and value names have separate namespaces. A type use resolves in
the type namespace, and a value use in the value namespace. A logical
value argument remains a value use even when it occurs inside a type:
in `Ref<k, T>`, `k` is a logical value and `T` is a type.

r[mod.names.lookup]
Within the required namespace, unqualified lookup selects the innermost
lexical binding, a declaration or import of the current module, a primitive
type, then a prelude binding. A child module does not inherit its parent's
unqualified names or imports: use `super::name` or an explicit import.
If the selected binding is unsuitable, lookup does not retry an outer one.
Module declarations do not capture enclosing runtime locals.

r[mod.names.module]
Module names and module aliases belong to the type namespace. A
module/type prefix of a qualified path is resolved in that namespace, so
a local value of the same name does not hide it. A module is not itself
a data type or a value. A module alias conflicts with a visible type of
the same name under the ordinary collision rules.

r[mod.names.struct]
A named-field struct introduces its name only in the type namespace.
Brace construction and struct patterns resolve their struct path there.
A function of the same spelling may coexist in the value namespace;
`Point { x: 3 }` uses the struct, while `Point(3)` resolves a value to call.
Field visibility and all construction and ownership requirements still
apply.

r[mod.names.block]
A named declaration permitted inside a block is in scope throughout that
block, including before its definition. It may hide an outer declaration
in earlier text. Forward references do not reorder runtime execution or
initialization and do not grant a nested declaration access to captures.

r[mod.names.binders]
The names in one ordinary parameter list or one binding pattern may not
repeat. Every generic parameter in one generic list has a distinct name,
including across type, const and logical parameters. This uniqueness
rule does not merge the type and value namespaces elsewhere.

r[mod.names.pattern]
A bare pattern name is looked up in the value namespace. A constant or
in-scope payload-free variant is matched, subject to pattern typing. A
constructor requiring a payload used without one, or a static used as a
pattern, is an error. Other names introduce a fresh binding, including
names that resolve to an existing local; they do not compare with that
local's value. A constant or constructor that fails typing is not
reinterpreted as a binding. The scrutinee's type does not bring variant
names into scope.

## Visibility

r[mod.vis]
Every item, field and ordinary method has a declared visibility. Its
effective external reach also depends on accessible paths and re-exports.

| Written | Visible in |
|---|---|
| nothing or `pub(self)` | The declaring module and its descendants |
| `pub(super)` | The parent module and its descendants |
| `pub(in crate::a)` | The named ancestor module and its descendants |
| `pub(crate)` | This crate |
| `pub` | Any crate with an accessible path |

A restricted path starts with `crate`, `self` or `super` and names the declaring
module or an ancestor through module declarations, not imported aliases.
`pub(in self)` is `pub(self)`; `pub(in super)` is `pub(super)`. The crate root
has no `super`. `pub(mod)` and `pub(pkg)` are rejected with migration guidance;
no package-wide private visibility bridges separate crate roots.

r[mod.vis.default]
Without a visibility modifier, an item is accessible in its declaring
module and all descendants, whether inline or out of line. Ancestors and
siblings have no reciprocal private access. Private fields and methods
follow the same rule; sharing a physical file does not grant access.

r[mod.vis.fields]
A field may declare wider visibility than its containing struct. Access requires
both access to the struct and the field; `pub` on a field does not publish its
struct. A struct literal and a pattern that names a field need that field to be
visible. Signature exposure is checked at the resulting effective visibility,
not at a field's visibility in isolation from its container.

r[mod.vis.signature]
An exposed signature or contract may name only declarations whose declared
visibility permits use throughout that API's effective audience. Determine that
audience through containment, re-exports and semantic exposure from other public
signatures, not the pub keyword alone. A pub type in a private module can become
externally usable through a public signature even without a publicly writable
path; inference does not permit naming through a private module. This does not
widen a genuinely private declaration or grant access to private members. This includes types, traits,
propositions, permissions, functions and constants used in types, bounds,
`needs` and `gives`. Each field, method and associated declaration is
checked at its effective visibility, including its container. An externally
accessible public field may not expose a private
type, predicate or inaccessible sibling in its type; a private field of
a public struct may keep a private representation. Publishing a logical
function's declaration does not expose its body (`logic.fn.opaque`).

r[mod.vis.method]
An ordinary method's default visibility is its declaring module and
descendants. Explicit visibility may widen it within the restrictions of
`mod.vis`. Publishing the type does not publish its ordinary methods.

r[mod.vis.trait]
Every trait member inherits the trait's visibility: required and
default runtime methods, logical methods and laws, and associated types.
Neither a member declaration nor its implementation accepts a separate
visibility modifier. The implementation's module does not restrict the
member's inherited visibility. Signature, lookup and contract checks
still apply.

r[mod.vis.local]
An item can be named only through an accessible path: each module segment
and the final binding must be accessible at the use. An explicit `pub use`
may expose an item from a private module if the item itself permits the
requested visibility. Re-exporting a private or crate-restricted item more
widely is an error. Re-exports add paths to the same declaration identity;
they do not clone a type, contract or implementation or grant field access.
A named alias cycle with no underlying declaration is an error.

## Imports

r[mod.use]
`use path;` imports a visible module or declaration under its last name.
`crate::`, `self::` and `super::` anchor paths in the current crate, module
and parent. Otherwise the first segment resolves a current-module binding
or a declared dependency alias (a local binding takes precedence). `::name`
explicitly selects a dependency alias. Dependency aliases must be unique.
An imported module permits qualified access. There is no implicit use of
the current package name as a second root of this crate.

r[mod.use.forms]
`use a::b::c as n;` imports the target as `n`. Brace lists nest, permit a
trailing comma, and import only their listed names, with per-entry aliases:
`use a::{self, b::{X, Y as Z}};` introduces `a`, `X` and `Z`.
Within a brace list, `self` selects the prefix in the type namespace only;
it may be renamed, as in `use a::{self as m, X};`.
`use path as _;` checks and imports its target without creating a name.
For a trait this enables method lookup; repeated anonymous imports do not
collide. A visibility modifier still checks the target's exportability, but
an anonymous import supplies no named public path.
An alias after the whole list, `use a::b::{X} as n;`, is an error.
An enum is a path prefix for its variants: `use a::Color::{Red, Green};`
imports two variants by name. Trait associated items and other type members
are not imported. `use path::*;` and nested entries such as
`use a::{X, b::*};` are errors under mod.use.glob.

r[mod.use.glob]
There is no glob import. A `*` in a use tree is an error wherever it is
written: as the whole tree after a path, as an entry of a brace list, with
or without a visibility modifier, and whatever the path names. Every name an
import or a re-export binds is written in that import, as its last path
segment, as `self` in a brace list, or as its alias.

A module's contents are used by naming them, or by importing the module and
qualifying. The prelude of mod.prelude is a fixed table of names, not a glob.

```
use app::shapes::{Circle, Square};
use app::color::Color::{Red, Green};
use app::math as m;                 // accept: then m::add(a, b)
pub use crate::lexer::{Token, lex}; // accept: a re-export names its items
```

```
use app::shapes::*;                 // reject: mod.use.glob
pub use crate::lexer::*;            // reject: mod.use.glob
use app::color::Color::*;           // reject: mod.use.glob
use app::{math::*, shapes::Circle}; // reject: mod.use.glob
```

```
use app::math as m;
use app::math::{add as plus, one}; // accept: m, plus and one are explicit
```

```
use app::math::{add} as m; // reject: mod.use.forms
```

r[mod.use.namespaces]
Except for a brace-list `self` import, a named import selects every accessible
binding of the selected name across
the type and value namespaces. An alias renames each binding. Each binding
retains its defining identity, crate and visibility; the import adds no
private access. No accessible target is an error. A public re-export must
be legal for every selected binding and cannot silently omit one.

r[mod.use.file]
An import at module scope applies to that logical module only, independent of
inline or out-of-line placement. A block-local use is an item in that block's
lexical scope, including before its written position; it cannot capture runtime
locals. A visibility modifier never extends that lexical scope. A descendant module may explicitly
import an accessible parent binding, but does not inherit it unqualified.

r[mod.use.clash]
A named import conflicts with another import or declaration of the same name
in the same scope and namespace, including an identical repeated import.
A collision in either imported namespace rejects the import. An explicit
binding may shadow an implicit prelude binding.

r[mod.prelude]
A fixed set of standard names is usable in every file without an import.
The table records the current compiler inventory. The RFC 0006 migration
removes the ordinary model, snap and final bindings from this table; their bang
replacements are syntax under builtin.syntax. `model` is removed; `snap` and
`final` remain until their uses move to the bang forms.

| Names | Declared in |
|---|---|
| `Option`, `Some`, `None` | `std::option` |
| `Result`, `Ok`, `Err` | `std::result` |
| `Vec` | `std::vec` |
| `String` | `std::text` |
| `Box` | `std::boxed` |
| `Ptr`, `size_of`, `align_of` | `std::mem` |
| `Copy`, `Discard`, `Drop`, `Logical`, `Closed`, `Phantom` | `std::marker` |
| `PartialEq`, `Eq`, `PartialOrd`, `Ord` | `std::cmp` |
| `Clone` | `std::clone` |
| `Hash` | `std::hash` |
| `Debug` | `std::fmt` |
| `Iterator`, `Iterate`, `IterateMut`, `Consume` | `std::iter` |
| `assert`, `unreachable` | `std::ops` |
| `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `Model`, `snap`, `final` | `std::logical` |
| `Lifetime` | `std::lifetime` |
| `Abort`, `Heap`, `Globals` | `std::perm` |
| `Any` | `std::any` |

The names of an accepted RFC that is still being built join the table above
when its build lands. The two rows for draft RFC 0016 describe its proposed
build only. They add no names to the current inventory before it lands.

| Names | Declared in | RFC |
|---|---|---|
| `Some` | `std::any` | 0066 |
| `Or`, `Exists` | `std::logical` | 0070 |
| `Send` | `std::marker` | 0134 |
| `Spawn`, `Suspend`, `Deadlock` | `std::thread` | 0134 |
| `Schedule` | `std::fiber` | 0150 |
| `Structural` | `std::cmp` | 0016 |
| `DerivedModel` | `std::marker` | 0016 |

A declaration or import of the module, with one of these
names hides it. Every other name of `std` is imported. Built-in bang forms
are syntax, not prelude bindings, and cannot be shadowed this way.

r[mod.use.c]
`use "header.h" { .. }` imports C declarations
([trust.import](11-trust-and-c.md)). The string form is not a module path.

r[mod.use.reserved]
`import` and `export` are reserved words. Neither is a name, and neither
begins a declaration.

## Methods

r[mod.impl.package]
An ordinary `impl Type` is written only in the crate defining the underlying
user-defined type. It may be in any module there, with no privilege to
private fields outside the ordinary visibility rules. Sharing a package
or re-exporting a type does not transfer ownership. Primitive implementations
retain `mod.std.builtin`; trait implementations retain `mod.coherence`.

r[mod.method.own]
A type's inherent methods need no trait import, but retain their declared
visibility. Trait methods are not inherent merely because their implementation
is in the type's defining crate. The declaration index determines available
implementations independently of bodies or source traversal order.

r[mod.method.outside]
A trait method is a candidate for dot-call lookup when the trait itself is in
scope by declaration, named or anonymous import, the prelude, or an applicable
generic bound. Importing only its declaring module is insufficient. The rule
does not depend on where the implementation is written. Explicit
`Trait::method` remains available subject to visibility and implementation
selection. Aliases do not change declaration or implementation identities.

r[mod.method.clash]
Duplicate inherent methods for a type remain an error. Members of distinct trait
applications retain their application identity even in the type's own crate;
same-named members of distinct traits or nonoverlapping applications do not
conflict merely by name. At a given applicable receiver candidate, an accessible
inherent method takes precedence over trait methods. On an abstract
receiver, consult blanket implementations only if its bounds supply no
method of that name. Count a blanket method only when its trait is in
scope and its premises hold. When every applicable
candidate is a member of one trait at different trait arguments, the call is a
call of that trait's member with the receiver type as `Self` and the trait's
arguments found from the call's arguments, as `<u16 as Truncate<_>>::truncate(x)`
would be: `u16::truncate(3u8)` selects `Truncate<u8>`. The call's arguments are
checked as at any generic call, so an unsuffixed literal that nothing else fixes
is an `i32` (`types.primitive`), and a call no implementation meets is rejected
for its bound. Otherwise multiple applicable in-scope trait methods make the call
ambiguous; select a trait application with `<S as Family<u32>>::make()` or an
unambiguous trait-qualified call. A receiver
passed as the first argument of either qualified form follows
`values.modes.call-site`. For an `&self` method, write `Trait::method(&x, ..)`.
Qualification does not repair duplicate inherent methods or overlapping impls.
Existing receiver modes, conversions, visibility, bounds and permissions apply.

## Dependencies

r[mod.cycles]
Modules in one crate may depend on each other cyclically. The resolved
crate dependency graph for a build must be acyclic. A binary may depend on
its package's library, and an integration-test crate may depend on that
normal library; the library does not depend back on either test or binary.
Dependencies specific to a test build are separate graph edges.

r[mod.check]
Each item is checked against declarations, without checking other runtime bodies,
even in a cyclic module graph. A runtime body-only edit rechecks that body, not
all of its module or crate. An authorized explicit logical opening under chapter
22 records a proof-body dependency; changing it invalidates proofs depending on
that opening. Ordinary calls to unchanged signatures remain signature-only.

r[mod.declaration.complete]
An item's exported guarantees come from its declaration: types, contract,
class, visibility and, for a type, fields, layout and model. A proof may
add a local body dependency through an authorized explicit opening under
chapter 22; this does not add an inferred guarantee to the item's public
signature. This is a proposed revision under RFC 0008.

r[mod.signature]
Each module has a declaration signature sufficient for its dependents,
including declarations reachable under descendant privacy, layouts,
contracts and relevant implementation-index entries. A crate's exported
signature contains its externally reachable API and re-export identities.
Signatures are produced from declarations before runtime bodies are checked.
A module can be checked and compiled using dependency signatures without
checking their runtime bodies. Explicit logical openings retain their separately
tracked proof-body inputs under chapter 22. Each signature and artifact is
configuration-specific.

*(informative)* Modules are separately compilable and items remain units of
parallel checking and caching within them. Visibility limits source access,
not the compiler metadata necessary to check/layout a type. Private layout
changes may invalidate code generation. Linking needs the reachable bodies;
release inlining/specialization records extra body dependencies. Source module
shape does not force an object file or compiler invocation per module.

r[mod.coherence]
A trait implementation must satisfy mod.coherence.orphan. Across the selected
build's crate graph, receiver and ordinary trait-argument patterns must not
overlap, ignoring logical indices as specified by gen.impl.coherence. Bounds,
associated outputs and logical inequality proofs cannot distinguish overlapping
heads; applying a candidate still requires its bounds and logical constraints.
Associated definitions do not participate in selecting one (gen.assoc). Aliases and re-exports
preserve identity. Implementations are indexed from declarations before body
checking, so overlap is detected across files and modules. Ownership does not
prove non-overlap or discharge trait laws. Include blanket and generated implementations.
A blanket belongs in the trait’s declaring module (`gen.impl.no-blanket`).
The ban on specialization remains in force.

r[mod.coherence.orphan]
For impl<P...> Trait<A1, ..., An> for SelfType, the implementing crate must define
Trait, or satisfy this ordered type test. Consider SelfType, A1, ..., An; let L
be the first local type. L must exist, and no uncovered implementation type
parameter may occur in the types preceding L. A local type has an outer nominal
struct, enum, union or permission constructor defined in this crate; its type arguments
may be foreign. Normalize transparent aliases before testing: an alias or
re-export does not create ownership. A foreign constructor applied to a local
argument is not itself local. Type parameters inside an ordinary concrete type
constructor are covered (for example Vec<T> or a tuple containing T); bare T is
uncovered. An unresolved associated projection establishes neither locality nor
coverage by itself; the structural model `ModelOf<S<B..>>` that a head may name
(`core.check.impl.founded`) is local exactly when `S` is, and covers type parameters as `S<B..>` does. Library wrappers, including Box and reference wrappers, have
no privileged fundamental-type exception. Value/logical arguments, where-bounds,
associated item definitions and method bodies do not provide a local type anchor.
Inherent impl ownership remains mod.impl.package. Crate identity, not package
co-location or a source alias, determines ownership.

## The standard library

r[mod.std]
The standard library is the package `std`. Every package may use it, and
no other package is named `std`.

r[mod.std.builtin]
Some names of `std` are declared by the specification and not by its
source: the primitive types of [types.primitive](02-types.md), in
`std::prim`; `Ptr`, `size_of` and `align_of`, in `std::mem`; `Copy`,
`Discard`, `Logical`, `Closed` ([gen.any.closed](23-trait-values.md)) and
`Phantom` ([types.class.phantom](80-proposed-permissions-as-structs.md)), in
`std::marker`; and `Nat`,
`Int`, `Seq`, `Set`, `Prop`, `Snap` and `Held`,
in `std::logical`; and the root permissions `Abort`, `Heap` and `Globals`
([perm.root](18-proposed-fungible-contracts.md)), in `std::perm`, beside
`Share`, which are also in the prelude. For `mod.coherence` and `mod.method.own` that module is
the one that declares them, and an `impl` block with no trait for one
of the primitive types is written nowhere else. The names of the primitive
types are usable in every file without an import, as the prelude's are.
`Any`, the type former of trait values
([gen.any.type](23-trait-values.md)), is declared by the specification in
`std::any` and is in the prelude. Every path or import that reaches it
there, such as `std::any::Any`, names the same declaration, and is "the
prelude's `Any`" of `syntax.any.type` and `syntax.any.pattern`. No `impl`
block names it ([gen.any.no-impl](23-trait-values.md)). `Some`, the type
former of static trait values ([gen.some.type](23-trait-values.md)), is
declared by the specification in `std::any` the same way, is in the
prelude, and is "the prelude's `Some`" of `syntax.any.type`; the variant
`Some` of `Option` is in the namespace of values and neither hides the
other.

r[mod.std.pending]
In `std`, a function's body may be written `{ .. }`: the function is
declared and its body is still to be written. A call of it is checked
against its declaration as any call is (`mod.check`). A program from which
such a function can be reached cannot be built. Outside `std`, a body
written `{ .. }` is an error.

r[mod.std.trusted]
A function of `std` may be a trusted declaration: it has no body, and its
whole contract is assumed. Every such declaration is one of the trusted rules of
the trust model ([design/TRUST.md](../design/TRUST.md)): the share rules,
the memory primitives and the lifetime rules. Outside `std`, only an
imported C function may assume its whole contract ([trust.import.contract](11-trust-and-c.md)).
RFC 0011 also permits a source function in any package to mark its checked
body with `trusted "reason"` and introduce explicit proof assumptions at
the sites allowed by [trust.assume.local](11-trust-and-c.md).

r[mod.std.trusted.checked]
Three functions of `std::lifetime` are trusted and have a body:
`project_ref`, `project_mut` and `split_mut`
([life.project, life.split](10-lifetimes.md#selecting-a-part)). The body is
checked as any body is. They assume no proof ([trust.assume.local](11-trust-and-c.md))
and call no C function, so their contracts are proved. The mark allows them
one thing, to build a `Ref` or a `RefMut` from its fields. No other function
that runs builds one or changes a field of one, whether or not it is marked
`trusted`, within `std::lifetime` or outside it.
