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
(`mod.spec.private`). Paths, privacy, models, layout, logical unfolding
and coherence are those of that module ([chapter 16](16-modules.md)). The
rules of this chapter only reject a pair; none changes what the merged
module means.

A module has at most one spec and at most one implementation, after
configuration has selected the active declarations
([chapter 19](19-configuration-and-tests.md)). Neither block is reopened.
An `impl mod m` with no active `spec mod m` in the same parent is an
error. Two specs of one name, or a `mod m` beside a `spec mod m`, collide
as any two declarations of one name do
([mod.names.collision](16-modules.md)). A module declared with plain `mod`
is unchanged.

r[mod.spec.syntax]
The two forms are items:

```
spec-mod    = `spec` `mod` name ( `;` | `{` item* `}` )
impl-mod    = `impl` `mod` name ( `;` | `{` item* `}` )
```

`spec` is a word only where an item starts and `mod` follows it; elsewhere
it is a name. `impl` followed by `mod` and a name starts an `impl-mod`,
not an implementation for a type. A spec takes a visibility as `mod` does;
an implementation takes none. Each form is inline or loads a file exactly
as `mod name` does ([mod.no-declaration](16-modules.md),
[mod.path](16-modules.md)). The two blocks of one module may not load the
same file.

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
| A function of any kind (runtime, logic, accessor), free or a member of a declared `impl` | It has its body, or is a trusted or imported declaration that has none | It ends in `;` otherwise |
| A struct with named fields | Its field list has no `..` | The last entry of its field list is `..` |
| Every other declaration: tuple struct, enum, union, trait, type alias, constant, static, import, re-export, proposition, permission | Always | Never |

`trusted "reason"` and `extern` are written in the spec on the functions
they apply to. An open function is not trusted and assumes nothing
([trust.import.contract](11-trust-and-c.md)).

A declared `impl`, inherent or for a trait, is written with its head and
where-clauses, the value of each associated type, and each member the
module supplies. A member of an inherent `impl` has its visibility there.
A trait member the declared `impl` does not list uses the trait's default.
A trait is written whole, with its default bodies.

A child module declared in a spec is itself a `spec mod`. A spec holds no
plain `mod` and no `impl mod`.

r[mod.spec.closed]
Outside function bodies, a name written in a spec is resolved without the
implementation: a declaration or an import written in the `impl mod` of
that module, or in a plain child module of it, is not in scope. This
covers signatures and contracts, field types, the initializers of
constants and statics, the targets of aliases and re-exports, the heads
and associated types of declared `impl`s, and attributes. A function body
written in a spec is resolved in the whole module, as a body in the
implementation is.

An import written in a spec is in scope in the implementation. An import
written in an implementation is in scope there and in function bodies of
the spec.

r[mod.spec.final]
A complete item is written once, in the spec. The implementation does not
write it again, with the same text or another. A function body in a spec
is checked as any body of the module is.

Neither a signature nor a logic function body written in a spec may
`unfold!` a function whose body is written in the `impl mod` of that
module. The error is at the `unfold!`. So the expansion of an `unfold!`
in a spec signature contains no body from the implementation, directly or
through a body it opens.

## What an implementation holds

r[mod.spec.restate]
For each open function of the spec, the implementation writes the function
again with its body. The restated signature has the same kind, the same
generic parameters with their bounds and defaults, the same parameters and
modes, the same results, and the same `needs` and `gives` entries with the
same entry names. The two signatures must be equal after renaming
parameters, results and generic parameters consistently, replacing
transparent type aliases by their definitions, and expanding each written
`unfold!`. No other equivalence is used: `x < 100` and `x <= 99` differ.
A restated function is not marked `trusted` or `extern`. A caller sees the
spec's signature and the spec's names.

An open member of a declared `impl` is restated in an `impl` block of the
implementation with the same head after renaming its generic parameters.
That block does not write the associated types again. For a trait, it
supplies no member the declared `impl` does not list.

No item written directly in an implementation has a visibility modifier,
and neither has a field of a struct or a member of an `impl` written
there. Each takes its visibility from the spec, or is private
(`mod.spec.private`).

r[mod.spec.fields]
For each open struct of the spec, the implementation writes the struct
with all of its fields, and with the same generic parameters, bounds and
where-clauses. The fields the spec lists come first, in the spec's order,
with the same names and types. The other fields are private to the module.
The attributes of the declaration (derives and classes) are written in the
spec and checked against the whole struct; writing them again in the
implementation is an error.

Outside the module such a struct is a struct with private fields, and
nothing more is hidden. Its model is the structural model with those
fields not visible ([types.logical.model.visibility](02-types.md)) unless
the spec declares an implementation of `Model`. What depends on the fields
of a struct depends on the hidden ones too, as it does for private fields:
`size_of` and `align_of` ([mem.layout](09-memory.md)), whether an
instance at a `?Discard` argument is `Discard`
([types.class.discard.param](02-types.md)), whether a type that holds the
struct inline is finite (`types.decl.finite`, RFC 0045), and what the
struct holds ([types.logical.held](02-types.md)).

r[mod.spec.private]
An item of the implementation that completes nothing in the spec is
private to the module and its descendants ([mod.vis.default](16-modules.md)).
It may be a function, a type, a constant, a static, an import, a member of
an inherent `impl` the spec does not list, or a plain child module, such
as a test module. A plain child module written in an implementation
follows the ordinary rules inside, except the next paragraph.

An implementation of a trait written in the implementation block, or in a
plain child module of it, must be declared in the spec, unless the trait
or a type in its head is private to the module.

## Completeness

r[mod.spec.complete]
A spec with an open item needs an implementation. When an active
implementation is present, it must restate every open function and every
open struct of the spec, including those no caller uses; an item it leaves
out is an error at the item in the spec. A spec with no open item is
complete with no implementation, or with one that holds only private
items.

A module whose spec has an open item and which has no active
implementation is *incomplete*. A use of an incomplete module is checked
against its spec. A use that needs a fact about an open struct that
depends on its hidden fields (`mod.spec.fields`) is an error that names
the missing implementation. An open logic function with no body is not
assumed and cannot be opened ([logic.unfold.checked](22-logical-unfolding.md)).

Checking a package reports each incomplete module. A package with an
incomplete module is not built, tested or run, and is not used as a
dependency of another package.

## Rules revised on acceptance

| Rule | Revision |
|---|---|
| `mod.module` | A module has one definition, written as `mod`, or as a `spec mod` with at most one `impl mod` |
| `mod.no-declaration`, `mod.path` | Apply to `spec mod name;` and `impl mod name;` as to `mod name;` |
| `mod.names.collision` | A `spec mod m` and its `impl mod m` do not collide |
| `mod.signature`, `mod.declaration.complete` | For a module with a spec, the declaration signature is the spec, together with the fields of its open structs for the facts `mod.spec.fields` lists |
| `mod.std.pending`, `mod.std.trusted` | Unchanged. In std, inside a spec, a function ending in `;` without `trusted` and a field list ending in `..` are open items, not parts still to be written |
| `syntax.item`, `syntax.fn`, `syntax.data` (RFC 0028) | Add the two item forms; a free function ending in `;` and a field list ending in `..` are allowed in a spec |
| `syntax.lex.contextual` (RFC 0028) | Add `spec` before `mod` at the start of an item, and `mod` after `spec` and after `impl` |
