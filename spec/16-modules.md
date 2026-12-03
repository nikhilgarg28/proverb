# 16. Modules, crates and packages (proposed revision)

The revisions in this chapter are proposed by [RFC 0006](../design/rfcs/0006-code-organization.md).
The accepted directory/file-private design remains the baseline until owner
acceptance. Existing fixtures are preserved; migration is not implementation.

## Units

r[mod.module]
A module is a logical namespace declared by `mod`, inline or in a source
file. Each crate has a root module. Declarations and imports belong to that
module, not to a physical file shared by several modules. A module has one
definition; source directories alone introduce no names. Proposed RFC 0007
adds an inline interface/implementation pair as one definition under
`iface.declaration`, not two modules.

r[mod.names.collision]
Two declarations or imports with the same name in the same module and
namespace conflict, even if both are private or both select the same item.
Distinct child modules may have same-named private declarations. Inactive
configuration branches contribute no declarations or collisions. Proposed RFC
0007 matching interface completions (`iface.names`) complete one binding rather
than conflict with it; unrelated same-name declarations still conflict.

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
to that directory. There is no implicit directory inclusion or `#[path]`
override. An undeclared source file is not part of the program.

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

A restricted path must name an ancestor of the declaration. The crate root
has no `super`. `pub(mod)` and `pub(pkg)` are rejected with migration guidance;
no package-wide private visibility bridges separate crate roots.

r[mod.vis.default]
Without a visibility modifier, an item is accessible in its declaring
module and all descendants, whether inline or out of line. Ancestors and
siblings have no reciprocal private access. Private fields and methods
follow the same rule; sharing a physical file does not grant access.

r[mod.vis.fields]
A field's visibility is no wider than its struct's. A struct literal and a
pattern that names a field need that field to be visible.

r[mod.vis.signature]
An exposed signature or contract may name only declarations visible
wherever that part of the API is visible. This includes types, traits,
propositions, permissions, functions and constants used in types, bounds,
`needs` and `gives`. Each field, method and associated declaration is
checked at its own visibility. A public field may not expose a private
type, predicate or inaccessible sibling in its type; a private field of
a public struct may keep a private representation. Publishing a logical
function's declaration does not expose its body (`logic.fn.opaque`).

r[mod.vis.method]
An ordinary method's default visibility is its declaring module and
descendants. Explicit visibility may widen it within the restrictions of
`mod.vis`. Publishing the type does not publish its ordinary methods.

r[mod.vis.trait]
Every trait member inherits the trait's visibility: required and
default runtime methods, logical methods and laws, and associated types (plus proposed RFC 0007 associated constants).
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
An alias cycle with no underlying declaration is an error.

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
`use a::b::c as n;` imports the target as `n`. A braces list imports
only its listed names, with optional per-entry aliases:
`use a::b::{X, Y as Z};` introduces `X` and `Z`, not `b` or `Y`.
An alias after the whole list, `use a::b::{X} as n;`, is an error.
Import the module separately when both its alias and selected members
are wanted. There is no form that brings in every name.

```
use app::math as m;
use app::math::{add as plus, one}; // accept: m, plus and one are explicit
```

```
use app::math::{add} as m; // reject: mod.use.forms
```

r[mod.use.namespaces]
An import introduces every accessible binding of the selected name across
the type and value namespaces. An alias renames each binding. Each binding
retains its defining identity, crate and visibility; the import adds no
private access. No accessible target is an error. A public re-export must
be legal for every selected binding and cannot silently omit one.

r[mod.use.file]
An import applies to its logical module only, independent of inline or
out-of-line placement. A descendant may explicitly import an accessible
parent binding, but does not inherit it unqualified.

r[mod.use.clash]
An import conflicts with another import or declaration of the same name
in the same module and namespace, including an identical repeated import.
A collision in either imported namespace rejects the import. An explicit
binding may shadow an implicit prelude binding.

r[mod.prelude]
A fixed set of standard names is usable in every file without an import.
The table records the current compiler inventory. The proposed RFC 0006
migration removes the ordinary model, snap and final bindings from this table;
their bang replacements are syntax under builtin.syntax. Until that migration,
the inventory remains checked against the existing compiler, not the proposal.

| Names | Declared in |
|---|---|
| `Option`, `Some`, `None` | `std::option` |
| `Result`, `Ok`, `Err` | `std::result` |
| `Vec` | `std::vec` |
| `String` | `std::text` |
| `Box` | `std::boxed` |
| `Ptr`, `size_of`, `align_of` | `std::mem` |
| `Copy`, `Discard`, `Drop`, `Logical` | `std::class` |
| `PartialEq`, `Eq`, `PartialOrd`, `Ord` | `std::cmp` |
| `Clone` | `std::clone` |
| `Hash` | `std::hash` |
| `Debug` | `std::fmt` |
| `Iterator`, `Iterate`, `IterateMut`, `Consume` | `std::iter` |
| `assert`, `unreachable` | `std::ops` |
| `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `Model`, `model`, `snap`, `final` | `std::logical` |
| `Lifetime` | `std::lifetime` |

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
A type's own methods are its inherent methods and the methods of traits
implemented for it in its defining crate. They need no trait import, but
retain their declared visibility. The crate declaration index determines
this set independently of implementation bodies or source traversal order.

r[mod.method.outside]
A method of a trait implemented for the type outside its defining crate
is callable in a module importing the trait's declaring module, or where
that trait is in the prelude. Explicit `Trait::method` remains available
subject to visibility. Import and implementation aliases do not change
which crate owns a declaration.

r[mod.method.clash]
Two own methods of a type with one name are an error at the later
implementation. A call that could mean an own method or an outside method,
or either of two outside methods, is an error at the call. Either is
resolved by writing `Trait::method(x, ..)`.

## Dependencies

r[mod.cycles]
Modules in one crate may depend on each other cyclically. The resolved
crate dependency graph for a build must be acyclic. A binary may depend on
its package's library, and an integration-test crate may depend on that
normal library; the library does not depend back on either test or binary.
Dependencies specific to a test build are separate graph edges.

r[mod.check]
Each item is checked against the declarations it uses, without checking
other runtime function bodies, even in a cyclic module graph. A runtime
body-only edit rechecks that body, not all of its module or crate. The
explicit logical unfolding permitted by `logic.fn.opaque` records a proof
dependency on that logical definition; changing it invalidates those proofs.

r[mod.declaration.complete]
Everything about an item that other code can depend on is in its
declaration: its types, contract, class, visibility, and for a type its
fields, layout and model. Nothing is inferred from a body and made
visible outside it. Proposed RFC 0007 distinguishes an abstract interface view
from checked representation metadata: deferred type/constant definitions are
not public equations (`iface.type.abstract`, `iface.constant.abstract`), while
code generation still requires completed layout information (`iface.layout`).

r[mod.signature]
Each module has a declaration signature sufficient for its dependents,
including declarations reachable under descendant privacy, layouts,
contracts and relevant implementation-index entries. A crate's exported
signature contains its externally reachable API and re-export identities.
Signatures are produced from declarations before runtime bodies are checked.
A module can be checked and compiled using dependency signatures without
checking their bodies. Each signature and artifact is configuration-specific. Proposed RFC 0007
interface modules expose a sealed semantic view and separate completed artifact
metadata (`iface.layout`); declarations alone can provisionally check clients,
but cannot generate code that needs an unavailable representation.

*(informative)* Modules are separately compilable and items remain units of
parallel checking and caching within them. Visibility limits source access,
not the compiler metadata necessary to check/layout a type. Private layout
changes may invalidate code generation. Linking needs the reachable bodies;
release inlining/specialization records extra body dependencies. Source module
shape does not force an object file or compiler invocation per module.

r[mod.coherence]
A trait implementation is declared in the crate defining the trait or the
underlying type. Across the resolved crate graph there is at most one
applicable implementation of a trait for a type; aliases and re-exports
preserve identity. Implementations are indexed from declarations before
body checking, so overlap is detected across files and modules. This does
not permit blanket implementations or specialization.

## The standard library

r[mod.std]
The standard library is the package `std`. Every package may use it, and
no other package is named `std`.

r[mod.std.builtin]
Some names of `std` are declared by the specification and not by its
source: the primitive types of [types.primitive](02-types.md), in
`std::prim`; `Ptr`, `size_of` and `align_of`, in `std::mem`; `Copy`,
`Discard` and `Logical`, in `std::class`; and `Nat`,
`Int`, `Seq`, `Set`, `Prop`, `Snap` and `Held`,
in `std::logical`. For `mod.coherence` and `mod.method.own` that module is
the one that declares them, and an `impl` block with no trait for one
of the primitive types is written nowhere else. The names of the primitive
types are usable in every file without an import, as the prelude's are.

r[mod.std.pending]
In `std`, a function's body may be written `{ .. }`: the function is
declared and its body is still to be written. A call of it is checked
against its declaration as any call is (`mod.check`). A program from which
such a function can be reached cannot be built. Outside `std`, a body
written `{ .. }` is an error.

r[mod.std.trusted]
A function of `std` may be a trusted declaration: it has no body, and its
contract is assumed. Every such declaration is one of the trusted rules of
the trust model ([design/TRUST.md](../design/TRUST.md)): the token rules,
the memory primitives and the lifetime rules. Outside `std`, only an
imported C function is trusted ([trust.import.contract](11-trust-and-c.md)).
