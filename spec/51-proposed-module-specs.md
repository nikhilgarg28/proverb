# 51. Proposed: module specs (RFC 0051)

**Every rule in this chapter comes from
[RFC 0051](../design/rfcs/0051-module-specs.md), which the owner accepted
on 2026-12-10. None is implemented.** The build moves these rules to
chapter 16 and revises the existing rules listed at the end of this
chapter as it says.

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
| A function of any kind (runtime, logic, accessor), free or a member of a declared `impl` | It has its body, or is a declaration that has none in any module (an imported C function; in std, a trusted declaration) | It ends in `;` otherwise |
| A struct with named fields, not `extern` | Its field list has no `..` | The last entry of its field list is `..` |
| Every other declaration: tuple struct, enum, union, trait, type alias, constant, static, import, re-export, proposition, permission | Always | Never |

For restating (`mod.spec.restate`), `trusted "reason"` and `extern` are
part of a function's signature: the spec writes the mark and the
implementation repeats it. An open function that is not marked `trusted`
assumes nothing ([trust.import.contract](11-trust-and-c.md)); one that is
marked assumes only what its body does under
[trust.assume.local](11-trust-and-c.md). What an implementation may not
add on its own, `trusted` functions among it, is in `mod.spec.private`.

A C import block, `use "header" { .. }`, is written in a spec whole.

In std, a function in a spec that is marked `trusted` and ends in `;` is
the complete trusted declaration of
[mod.std.trusted](16-modules.md), and the implementation does not write
it. A trusted function of std that has a body has it in the spec.

A declared `impl`, inherent or for a trait, is written with its head and
where-clauses, the value of each associated type, and each member the
module supplies. A member of an inherent `impl` has its visibility there.
A trait member the declared `impl` does not list uses the trait's default.
A trait is written whole, with its default bodies.

A child module declared in a spec is itself a `spec mod`. A spec holds no
plain `mod` and no `impl mod`. The implementation of a nested spec is an
`impl mod` written directly in the implementation of the enclosing
module.

r[mod.spec.closed]
Names in a spec are resolved as in the merged module. Outside function
bodies, it is an error for anything written in a spec to resolve to a
declaration or an import written *inside an implementation*: textually
inside an `impl mod`, at any depth, so in a plain child module, a nested
`impl mod` or a body there. The implementations that matter to a spec are
that of its module and those of the modules whose specs enclose it. A
function or struct that a spec declares is declared by the spec: its
restated copy is not a declaration written inside an implementation,
though its body and its unlisted fields are. This holds for an
unqualified name, for a path through `self`, `super` or `crate`, and for a
method or other member selected by a call or projection. It is also an
error when the member selected belongs to a trait that is in scope only
through an import written inside an implementation, or when a trait
implementation the spec relies on, as in `<u32 as Rep>::R`, is written
inside an implementation and not declared in a spec. The rule covers signatures and contracts, field
types, proposition arms, the initializers of constants and statics, the
targets of aliases and re-exports, the heads, where-clauses and associated
types of declared `impl`s, and attributes other than those written with a
body (`mod.spec.restate`). The rule rejects; it never makes a name mean
something other than it means in the merged module.

A member that another module's implementation adds to a type cannot be
selected in a spec either: `mod.spec.private` rejects every such member
that this spec could see.

A function body written in a spec may name what an implementation
declares, as a body in the implementation may. An import written in a
spec is in scope in the implementation.

r[mod.spec.final]
A complete item is written once, in the spec. The implementation does not
write it again, with the same text or another. A function body in a spec
is checked as any body of the module is.

No `unfold!` written in a spec may open a function whose body is written
inside an implementation (`mod.spec.closed`), or whose body, written in a
spec, resolves a name to a declaration written inside an implementation.
The one exception is an `unfold!` in the body of a function that is not a
logic function. The limit so covers signatures, logic function bodies and
every other place a spec can write an `unfold!`. The error is at the
`unfold!`. So the expansion of an `unfold!` that a client can see contains
no body and no name from an implementation, directly or through a body it
opens.

## What an implementation holds

r[mod.spec.restate]
For each open function of the spec, the implementation writes the function
again with its body. The restated signature has the same kind, the same
`trusted "reason"` and `extern` marks, the same generic parameters with their bounds and defaults, the same parameters and
modes, the same results, and the same `needs` and `gives` entries with the
same entry names. The two signatures must be equal after renaming
parameters, results and generic parameters consistently, replacing
transparent type aliases by their definitions, and expanding each written
`unfold!`. The comparison is on the resolved signatures, part by part in
the order written, where-clauses included. No other equivalence is used:
`x < 100` and `x <= 99` differ, and so do two orders of the same entries.
`mut` on a parameter and attributes are not compared; an attribute about
the body, such as `#[decreases]`, is written with the body. A caller sees
the spec's signature and the spec's names.

An open member of a declared `impl` is restated in an `impl` block
written directly in the implementation, with the same head and
where-clauses after renaming its generic parameters. That block does not
write the associated types again. For a trait, it supplies no member the
declared `impl` does not list. A declared `impl` with no open member is
not written again.

No item written directly in an implementation has a visibility modifier,
and neither has a field of a struct or a member of an `impl` written
there. Each takes its visibility from the spec, or is private
(`mod.spec.private`).

r[mod.spec.fields]
For each open struct of the spec, the implementation writes the struct
with all of its fields, and with the same generic parameters, bounds and
where-clauses. The fields the spec lists come first, in the spec's order,
with the same names and types, so that a listed field's type refers only
to listed fields. The other fields are private to the module.
The attributes of the declaration (derives and classes) are written in the
spec and checked against the whole struct; writing them again in the
implementation is an error. *(RFC 0212, not built)* `#[spare(..)]` for a field
that the spec doesn't list is written in the implementation
(`layout.spare.declare`).

Outside the module such a struct is a struct with private fields, and
nothing more is hidden. Its model is the structural model with those
fields not visible ([types.logical.model.visibility](02-types.md)) unless
the spec declares an implementation of `Model`. Every fact that depends on the
fields of a struct depends on the hidden ones too, as it does for private
fields. Examples are `size_of` and `align_of` ([mem.layout](09-memory.md)), whether an
instance at a `?Discard` argument is `Discard`
([types.class.discard.param](02-types.md)), whether a type that holds the
struct inline is finite (`types.decl.finite`, RFC 0045), what the
struct holds ([types.logical.held](02-types.md)), whether it is plain
data ([const.item](03-values-and-places.md)), and what a derive builds
from its shape.

r[mod.spec.private]
An item of the implementation that completes nothing in the spec is
private to the module and its descendants ([mod.vis.default](16-modules.md)).
It may be a function, a type, a trait, a constant, a static, an import, a member of
an inherent `impl` the spec does not list, or a plain child module, such
as a test module. A plain child module written in an implementation
follows the ordinary rules inside, except as this chapter says. No
`spec mod` is written inside an implementation.

Visibility keeps what is declared inside an implementation from being
named by other modules. The cases below are what visibility does not
cover. They are the rule; the aim they serve, that nothing written inside
an implementation is used outside the module unless a spec declares it,
is not a rule by itself. Each of the following, written anywhere inside
an implementation and not declared in a spec, is an error:

- an implementation of a trait, unless the trait is declared inside an
  implementation, or the implementing type, after transparent aliases and
  associated types are replaced by their values, has as its outermost
  constructor a struct, enum or union declared inside an implementation.
  A private trait declared in a spec has its implementations declared
  there;
- a member of an inherent `impl` for a type that is not declared inside
  an implementation, when the member's written visibility is wider than
  the outermost module with a spec that encloses it. The type may be one
  another module declares;
- a function marked `trusted` that the spec does not declare, a local
  function included;
- a C import block;
- an `extern` function or `extern` type declared with unrestricted `pub`,
  which would publish a symbol or a header declaration
  ([trust.abi.export](11-trust-and-c.md),
  [trust.abi.type.export](11-trust-and-c.md)). An `extern` function with
  no public symbol is an ordinary private item.

## Completeness

r[mod.spec.complete]
A spec with an open item needs an implementation. When an active
implementation is present, it must restate every open function and every
open struct of the spec, including those no caller uses, and hold an
`impl mod` for every nested spec that has an open item; an item it leaves
out is an error at the item in the spec. A spec with no open item is
complete with no implementation, or with one that holds only private
items.

A module whose spec has an open item and which has no active
implementation is *incomplete*. A use of an incomplete module is checked
against its spec. A use that needs a fact about an open struct that
depends on its hidden fields (`mod.spec.fields`) is an error that names
the missing implementation. An open logic function with no body is not
assumed and cannot be opened ([logic.unfold.checked](22-logical-unfolding.md)).

Checking a crate that has an incomplete module succeeds and reports
each one, in every configuration checked. Such a crate produces no
artifact: it is not built, tested or run, and is not used as a dependency
of another crate.

## Rules revised on acceptance

| Rule | Revision |
|---|---|
| `mod.module` | A module has one definition, written as `mod`, or as a `spec mod` with at most one `impl mod` |
| `mod.no-declaration`, `mod.path` | Apply to `spec mod name;` and `impl mod name;` as to `mod name;` |
| `gen.impl.no-blanket` | The one blanket implementation of a derived trait is written in the module that declares the trait. This holds for every module, with or without a spec |
| `mod.names.collision` | A `spec mod m` and its `impl mod m` do not collide |
| `mod.signature`, `mod.declaration.complete` | For a module with a spec, the declaration signature is the spec, together with the fields of its open structs for the facts `mod.spec.fields` lists |
| `mod.std.pending`, `mod.std.trusted` | Unchanged. In std, inside a spec, a function ending in `;` without `trusted` and a field list ending in `..` are open items, not parts still to be written |
| `syntax.item`, `syntax.fn`, `syntax.data` (RFC 0028) | Add the two item forms; a free function ending in `;` and a field list ending in `..` are allowed in a spec |
| `syntax.body-to-come` (RFC 0028) | `..` as the last entry of a struct's field list is also allowed in a spec, in any package, with the meaning of `mod.spec.fields` |
| `syntax.lex.contextual` (RFC 0028) | Add `spec` before `mod` at the start of an item. `mod` is a word after `spec`, and after `impl` when a name follows it |
