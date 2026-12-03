# 16. Modules and packages

## Units

r[mod.module]
A module is a directory of source files. Its files share the module's
type and value namespaces, subject to declaration visibility. A visible
module declaration needs no import or qualification in another file of
the module. File-private declarations are visible only in their declaring
file; moving one to another file can therefore change name resolution.

r[mod.names.collision]
Two declarations in the same module and namespace with the same name
conflict if some file can see both. File-private declarations in distinct
files may share a name. Widening either declaration so that both become
visible in a file makes that pair an error; lookup does not choose one.

r[mod.package]
A package is a tree of modules with one manifest. It is the unit that is
versioned, distributed and linked. Each directory of source files under the
package's root is one module of it.

r[mod.package.name]
A package's source name is declared in its manifest, independently of the
checkout directory's name. A normal package build requires valid naming
metadata and rejects its absence; it does not infer a replacement name
from the directory. A frontend input supplied with an explicit package
name, such as a test fixture, uses that name directly. Moving a checkout
preserves its package name; moving files between its internal directories
changes their module paths.

r[mod.no-declaration]
The modules of a package are the directories that exist. Nothing in the
source declares them.

## Names and scopes

r[mod.names.namespace]
Type and value names have separate namespaces. A type use resolves in
the type namespace, and a value use in the value namespace. A logical
value argument remains a value use even when it occurs inside a type:
in `Ref<k, T>`, `k` is a logical value and `T` is a type.

r[mod.names.lookup]
Within the namespace required by a use, lookup selects the innermost
lexical binding, then a file import, a visible declaration of the module,
a primitive type, or a prelude binding, in that order. If the selected
binding is unsuitable, the use is an error; lookup does not retry an
outer binding. A local integer hiding a function makes a call of that
name a type error.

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
Every item, field and method has one of four visibilities.

| Written | Visible in |
|---|---|
| nothing | The file that declares it |
| `pub(mod)` | The module |
| `pub(pkg)` | The package |
| `pub` | Every package that uses this one |

r[mod.vis.default]
With no keyword an item is visible only in its file. So a struct's fields,
and with them the invariant its proof fields state, are reachable only by
the code written beside it unless it says otherwise.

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
An ordinary method in `impl Type` is file-private unless `pub(mod)`,
`pub(pkg)` or `pub` widens its visibility. Publishing the type does not
publish its ordinary methods.

r[mod.vis.trait]
Every trait member inherits the trait's visibility: required and
default runtime methods, logical methods and laws, and associated types.
Neither a member declaration nor its implementation accepts a separate
visibility modifier. The implementation's file does not restrict the
member's inherited visibility. Signature, lookup and contract checks
still apply.

r[mod.vis.local]
Whether a name may be used is decided by the keyword on its declaration and
nothing else. There are no re-exports: a name has one path, through the
module that declares it.

## Imports

r[mod.use]
`use a::b::c;` imports the visible module or declaration named by the
path under the local name `c`. An imported module provides qualified
access such as `c::Name`. A path begins with a package name; the package
a file belongs to is named like any other.

```
use std::net::http;                       // http::Client
use std::net::http as h;                  // h::Client
use std::net::http::{Client, Request};    // Client, Request
```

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
An import introduces every binding of the selected target name that is
visible to its file across the type and value namespaces. An alias names
each of those bindings. A visible type may be imported when the value of
the same spelling is private. Each imported binding retains its original
identity, defining module/package and visibility; an alias grants no
additional access. No accessible target is an import error.

r[mod.use.file]
An import applies to the file it is written in.

r[mod.use.clash]
An import conflicts with a visible module declaration or another import
of its file that introduces the same name in the same namespace. This
includes an identical repeated import and importing a declaration already
visible from the file's own module. A file-private declaration in another
file does not conflict. A collision in either imported namespace is an
error, not permission to omit that binding. An import may shadow an
implicit prelude binding.

r[mod.prelude]
A fixed set of standard names is usable in every file without an import:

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

A declaration of the module, or an import of the file, with one of these
names hides it. Every other name of `std` is imported.

r[mod.use.c]
`use "header.h" { .. }` imports C declarations
([trust.import](11-trust-and-c.md)). The string form is not a module path.

r[mod.use.reserved]
`import` and `export` are reserved words. Neither is a name, and neither
begins a declaration.

## Methods

r[mod.impl.package]
An ordinary `impl Type` for a user-defined type is written only in the
package that defines the underlying type. It may be in another module
of that package, but gains no special access to private fields. Aliases
do not change the defining package. Primitive implementations retain
the restriction of `mod.std.builtin`; trait implementations retain
`mod.coherence`.

r[mod.method.own]
A type's *own methods* are the methods declared in its `impl` blocks and
the methods of every trait implemented for it in the module that
declares the type. They are callable wherever the type is visible, subject
to each method's visibility, with no import.

r[mod.method.outside]
A method of a trait implemented for the type in another module is
callable in a file that imports the module declaring the trait, or
where that trait is in the prelude.

r[mod.method.clash]
Duplicate ordinary own methods are rejected at the later declaration.
Members of distinct trait applications retain that application identity,
including when implemented in the type's own module. A short call is
rejected when receiver information, visible declarations and declared
bounds leave multiple candidates. A qualified call such as
`<S as Family<u32>>::make()` selects a trait application subject to the
ordinary visibility, coherence and bound checks. It does not repair
duplicate ordinary methods or overlapping implementations.

## Dependencies

r[mod.cycles]
The modules of one package may use each other in any pattern. Packages do
not: if package `a` uses package `b`, then `b` does not use `a`, directly or
through others.

r[mod.check]
An item is checked against declarations, except for explicitly opened logical
bodies authorized under chapter 22. A body change invalidates proofs depending
on that opening; ordinary calls to unchanged signatures do not cause rechecking.
This is a proposed revision under RFC 0008.

r[mod.declaration.complete]
An item's exported guarantees come from its declaration: types, contract,
class, visibility and, for a type, fields, layout and model. A proof may
add a local body dependency through an authorized explicit opening under
chapter 22; this does not add an inferred guarantee to the item's public
signature. This is a proposed revision under RFC 0008.

r[mod.signature]
A package has a signature: the declarations of its `pub` items, with the
layouts of the types they mention. It is produced from the package's
declarations alone. A package is checked and compiled against the
signatures of the packages it uses.

*(informative)* The package is the unit of distribution, not of
compilation. An implementation may check each item on its own and cache the
result, and may generate code for a development build item by item, because
a generic function there is compiled once
([gen.compile](07-generics.md)). A change to a field that is not visible
rechecks nothing, though code that holds the type by value is generated
again.

r[mod.coherence]
An implementation of a trait for a type is written in the module that
declares the trait or the module that declares the type
([gen.impl.coherence](07-generics.md)).

## The standard library

r[mod.std]
The standard library is the package `std`. Every package may use it, and
no other package is named `std`.

r[mod.std.builtin]
Some names of `std` are declared by the specification and not by its
source: the primitive types of [types.primitive](02-types.md), in
`std::prim`; `Ptr`, `size_of` and `align_of`, in `std::mem`; `Copy`,
`Discard` and `Logical`, in `std::class`; and `Nat`,
`Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `model`, `snap` and `final`,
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
