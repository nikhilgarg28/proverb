# 16. Modules and packages

## Units

r[mod.module]
A module is a directory of source files. Its files share one namespace: a
name declared in one file is used in another file of the module with no
import and no qualification. How a module is divided into files has no
effect on what its names mean.

r[mod.package]
A package is a tree of modules with one manifest. It is the unit that is
versioned, distributed and linked. Each directory of source files under the
package's root is one module of it.

r[mod.no-declaration]
The modules of a package are the directories that exist. Nothing in the
source declares them.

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
An item's signature mentions only types that are visible wherever the item
is.

r[mod.vis.local]
Whether a name may be used is decided by the keyword on its declaration and
nothing else. There are no re-exports: a name has one path, through the
module that declares it.

## Imports

r[mod.import]
`import a::b::c;` makes the module `c` usable in the file as `c`, and its
visible names as `c::Name`. A path begins with the name of a package; the
package a file belongs to is named like any other.

```
import std::net::http;                       // http::Client
import std::net::http as h;                  // h::Client
import std::net::http::{Client, Request};    // Client, Request
```

r[mod.import.forms]
`as` gives the module another name in the file. A braces list brings the
listed names into the file unqualified. There is no form that brings in
every name.

r[mod.import.file]
An import applies to the file it is written in.

r[mod.import.clash]
An import that introduces a name already declared in the module, or
already introduced by another import of the file, is an error.

r[mod.prelude]
A fixed set of standard names is usable in every file without an import.

r[mod.import.c]
`import "header.h" { .. }` imports C declarations
([trust.import](11-trust-and-c.md)). The string form is not a module path.

## Methods

r[mod.method.own]
A type's *own methods* are the methods declared in its `impl` blocks and
the methods of every interface implemented for it in the module that
declares the type. They are callable wherever the type is visible, subject
to each method's visibility, with no import.

r[mod.method.outside]
A method of an interface implemented for the type in another module is
callable in a file that imports the module declaring the interface, or
where that interface is in the prelude.

r[mod.method.clash]
Two own methods of a type with one name are an error at the later
implementation. A call that could mean an own method or an outside method,
or either of two outside methods, is an error at the call. Either is
resolved by writing `Interface::method(x, ..)`.

## Dependencies

r[mod.cycles]
The modules of one package may use each other in any pattern. Packages do
not: if package `a` uses package `b`, then `b` does not use `a`, directly or
through others.

r[mod.check]
Every item is checked against the declarations of the items it uses and
never against their bodies, in the same file or elsewhere. A change to a
body rechecks nothing else.

r[mod.declaration.complete]
Everything about an item that other code can depend on is in its
declaration: its types, contract, class, visibility, and for a type its
fields, layout and model. Nothing is inferred from a body and made
visible outside it.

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
An implementation of an interface for a type is written in the module that
declares the interface or the module that declares the type
([gen.impl.coherence](07-generics.md)).
