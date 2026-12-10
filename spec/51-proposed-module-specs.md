# 51. Proposed: module specs (RFC 0051)

**Every rule in this chapter is proposed by
[RFC 0051](../design/rfcs/0051-module-specs.md). None is accepted and none
is implemented.** If the RFC is accepted, these rules move to chapter 16,
and the existing rules listed at the end of this chapter are revised as it
says.

## One module in two blocks

r[mod.spec]
`spec mod m` and `impl mod m`, declared in the same parent module, are two
blocks of one ordinary module `m`. The pair means exactly the module
obtained by merging them: each item the spec declares has the visibility
the spec writes, and its body or fields from the block that writes them;
every other item of the implementation is private to `m`
(`mod.spec.private`). Paths, privacy, imports, models, layout, logical
unfolding and coherence are those of that module
([chapter 16](16-modules.md)). The rules of this chapter only reject a
pair; none changes what the merged module means.

A module has at most one spec and at most one implementation, after
configuration has selected the active declarations
([chapter 19](19-configuration-and-tests.md)). Neither block is reopened.
An `impl mod m` with no `spec mod m` in the same parent is an error. A
module declared with plain `mod` is unchanged.

r[mod.spec.syntax]
The two forms are items:

```
spec-mod    = `spec` `mod` name ( `;` | `{` item* `}` )
impl-mod    = `impl` `mod` name ( `;` | `{` item* `}` )
```

`spec` is a word only before `mod`; elsewhere it is a name. A spec takes a
visibility as `mod` does; an implementation takes none. Each form is
inline or loads a file exactly as `mod name` does
([mod.no-declaration](16-modules.md), [mod.path](16-modules.md)). The two
blocks of one module may not load the same file.

```
spec mod ring;                               // loads ring.prvb
#[path = "ring_impl.prvb"] impl mod ring;    // loads ring_impl.prvb
```

## What a spec holds

r[mod.spec.items]
A spec holds the declarations of its module. Each item is *complete* or
*open*:

| Item | Complete | Open |
|---|---|---|
| A function of any kind (runtime, logic, accessor), free or a member of a declared `impl` | It has its body | It ends in `;` |
| A struct | Its field list has no `..` | Its field list ends in `..` |
| Every other declaration: enum, union, trait, type alias, constant, static, import, re-export, proposition, permission | Always | Never |

A declared `impl` in a spec is written with its head, the value of each
associated type, and each member the implementation supplies itself. A
trait member it does not list uses the trait's default. A trait is written
whole, with its default bodies. A child module of a spec is itself a
`spec mod`; a spec holds no plain `mod`.

An open function outside a trait is not a trusted declaration and assumes
nothing ([trust.import.contract](11-trust-and-c.md)).

r[mod.spec.final]
A complete item is written once, in the spec. The implementation does not
write it again, with the same text or another. A function body in a spec
is checked as any body of the module is, and may name any item of the
module, whichever block declares it.

An `unfold!` in a signature written in a spec may open only a logic
function whose body is written in a spec. Opening one whose body is in an
implementation is an error at the `unfold!`.

## What an implementation holds

r[mod.spec.restate]
For each open function of the spec, the implementation writes the function
again with its body. The restated signature has the same kind, generic
parameters and bounds, parameters and modes, result names and types, and
`needs` and `gives` entries. The two signatures must be equal after
renaming bound names consistently, replacing transparent type aliases by
their definitions, and expanding each written `unfold!`. No other
equivalence is used: `x < 100` and `x <= 99` differ. A caller sees the
spec's signature, and the names of its contract entries.

No item written directly in an implementation has a visibility modifier,
and no field of a struct written there has one. An item or field takes its
visibility from the spec, or is private (`mod.spec.private`).

r[mod.spec.fields]
For each open struct of the spec, the implementation writes the struct
with all of its fields. Each field the spec lists is among them, with the
same name and type. The other fields are private to the module. The
attributes of the declaration (derives and classes) are written in the
spec and checked against the whole struct; the implementation does not
repeat them.

Outside the module such a struct is a struct with private fields, and
nothing more is hidden: its model is the structural model with those
fields not visible ([types.logical.model.visibility](02-types.md)) unless
the spec declares an implementation of `Model`, and `size_of` and
`align_of` are those of the whole struct ([mem.layout](09-memory.md)).

r[mod.spec.private]
An item of the implementation that completes nothing in the spec is
private to the module and its descendants ([mod.vis.default](16-modules.md)).
It may be a function, a type, a constant, a static, an import, an inherent
method on a type of the spec, or a plain child module, such as a test
module. A plain child module written in an implementation follows the
ordinary rules inside.

An implementation of a trait for a type the spec declares, written in the
implementation block, must be declared in the spec. An implementation of a
trait for a type that is private to the implementation needs no
declaration.

## Completeness

r[mod.spec.complete]
A pair is complete when the selected implementation restates every open
function and every open struct of the spec, including those no caller
uses. A spec with no open item is complete with no implementation, or with
one that holds only private items.

Checking a use of the module needs its spec and not its implementation,
except where the use depends on the layout of an open struct
([mod.check](16-modules.md)). Building a program needs every module it
contains to be complete. An open logic function with no body is not
assumed: a proof that calls it is checked against its signature, and the
program is not built until the body exists.

## Rules revised on acceptance

| Rule | Revision |
|---|---|
| `mod.module` | A module has one definition, written as `mod`, or as a `spec mod` with at most one `impl mod` |
| `mod.no-declaration`, `mod.path` | Apply to `spec mod name;` and `impl mod name;` as to `mod name;` |
| `mod.signature` | For a module with a spec, the declaration signature is the spec, together with the layout of its open structs |
| `syntax.body-to-come` (RFC 0028) | `..` in a struct's field list is also allowed in a spec, with the meaning of `mod.spec.fields` |
| `syntax.lex.names` (RFC 0028) | `interface` stays reserved with its existing error; `spec` is not a keyword |
