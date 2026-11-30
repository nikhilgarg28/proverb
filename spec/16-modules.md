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
| `pub(module)` | The module |
| `pub(package)` | The package |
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

## Dependencies

r[mod.cycles]
The modules of one package may use each other in any pattern. Packages do
not: if package `a` uses package `b`, then `b` does not use `a`, directly or
through others.

r[mod.check]
Every item is checked against the signatures of the items it uses and never
against their bodies, in the same file or elsewhere. The one exception is a
logic fn marked `transparent`
([logic.fn.opaque](05-logic.md)). A change to a body rechecks nothing else.

r[mod.coherence]
An implementation of an interface for a type is written in the module that
declares the interface or the module that declares the type
([gen.impl.coherence](07-generics.md)).
