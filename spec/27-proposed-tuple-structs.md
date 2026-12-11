# 27. Proposed: tuple structs (RFC 0025)

**Every rule in this chapter is from
[RFC 0025](../design/rfcs/0025-tuple-structs.md), which the owner accepted
on 2026-12-09. None is implemented yet.** These rules are to move to
chapter 2 beside `types.struct`, and the existing rules listed at the end of
this chapter are revised as it says.

r[types.struct.tuple]
A tuple struct is declared `struct Name<params>(V T, ..) where ..;` with
one or more fields, each a type `T` with an optional visibility `V`
([mod.vis](16-modules.md)). Its fields are named `0`, `1`, .. in order and
are read and written as `x.0`, `x.1`, .. Any type that a field of a struct
may have is allowed, including logical values, proofs and permissions. Its
classes are declared with `#[derive(..)]` and checked against its fields as
for any struct ([types.class.default](02-types.md)). A field's type may
mention the struct's parameters and not another field: there is no name
for one, and [types.struct.dependent](02-types.md) applies to structs with
named fields only. So the index equalities of
[perm.index-eq](08-permissions.md) and the opening of
[values.open.dependent](03-values-and-places.md) never relate two fields of
a tuple struct. These are rejected: `struct Name();`, which is written
`struct Name {}`; a list with an entry `name: T`, which declares an index
and is a permission record ([perm.record](08-permissions.md)); a list
followed by a brace body; and a literal or pattern in braces,
`Name { 0: e }`. A tuple struct is not `extern`.

r[types.struct.tuple.literal]
`Name(e0, .., en)` is a struct literal, not a call: it supplies every field
in order, under [types.struct.literal](02-types.md). An explicit `_` in a
proof field is a checked obligation, no field is left out, and a permission
argument is transferred as a permission field of a literal is. Each field
must be visible where the literal is written
([mod.vis.fields](16-modules.md)). A wrong number of fields is P0205.

r[types.struct.tuple.pattern]
`Name(p0, .., pn)` takes a tuple struct apart in a pattern, in `let` and in
`match`, binding each field by the pattern's mode
([values.match.modes](03-values-and-places.md)). `..` stands for any
number of fields not named, at most once. Each field named must be visible
([mod.vis.fields](16-modules.md)). A pattern that names fewer fields
without `..`, or more, is P0205.

r[types.struct.tuple.constructor]
Where a function pointer type is expected, the name of a tuple struct whose
fields are all runtime fields, with every generic parameter given, is the
address of its constructor, of type `fn(T0, .., Tn) -> Name<..>`
([fn.pointer.from](04-functions.md)), where every field is visible. A
logical, proof or permission field would be a logical, proof or permission
parameter, which a function pointer type cannot state, so a tuple struct
with one has no such constructor.

## Existing rules this chapter would revise

The owner accepted RFC 0025 on 2026-12-09, so these revisions are in force.
Where a rule named below still shows its earlier text in its own chapter,
the revision here governs until that chapter is rewritten to match.

| Rule | Revision |
|---|---|
| `types.struct` | "A struct has named fields" reads "A struct has named fields, or positional fields for a tuple struct ([types.struct.tuple](27-proposed-tuple-structs.md))"; "visible only in the file that declares the struct" reads "in the module", as [mod.vis.default](16-modules.md) says |
| `mod.names.struct` | A tuple struct introduces its name in the type namespace and, as its constructor, in the value namespace, as a variant with a payload does; a function of the same spelling in the same module is a clash (P0101). A struct with named fields is unchanged |
| `mod.names.pattern` | `Name(p..)` resolves `Name` in the value namespace to a tuple struct's constructor, as for a variant |
| `perm.record` | "`struct Name(index: T) { .. }` is rejected" is unchanged, and also covers `struct Name(index: T);`; `struct Name(T, ..);` is a tuple struct |
| `types.logical.model.structural` | The model of a tuple struct is a logical struct with the same positional fields, proof fields left out, the rest keeping their positions as names (`0`, `2` when field `1` is a proof) |
| `gen.derive.shape` | A tuple struct's shape uses `Field<"0", A>`, `Field<"1", B>`, ..; a derive reads positional names as names |
| `elab.table` | A new row: a tuple struct is a core struct whose fields are named `0`, `1`, ..; its literal, pattern and field paths are those of that struct, and its constructor, where T1 applies, is a generated function |
