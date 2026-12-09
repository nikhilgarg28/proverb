# 27. Proposed: tuple structs (RFC 0025)

**Every rule in this chapter is proposed by
[RFC 0025](../design/rfcs/0025-tuple-structs.md). None is accepted and none
is implemented.** If the RFC is accepted, these rules move to chapter 2
beside `types.struct`, and the existing rules listed at the end of this
chapter are revised as it says.

r[types.struct.tuple]
A tuple struct is declared `struct Name<params>(V T, ..);` with one or more
fields, each a type `T` with an optional visibility `V`
([mod.vis](16-modules.md)). Its fields are named `0`, `1`, .. in order and
are read and written as `x.0`, `x.1`, .. Any type that a field of a struct
may have is allowed, including logical values, proofs and permissions, and
the classes of a tuple struct follow from its fields as for a struct. A
field's type may mention the struct's parameters and not another field:
there is no name for one ([types.struct.dependent](02-types.md) applies to
structs with named fields only). An entry written `name: T` declares an
index, which is a permission record ([perm.record](08-permissions.md)), and
is rejected here. `extern struct Name(T, ..);` has C layout with the fields
in order.

r[types.struct.tuple.literal]
`Name(e0, .., en)` builds a tuple struct, supplying every field in order,
with the requirements of [types.struct.literal](02-types.md): an explicit
`_` in a proof field is a checked obligation, and no field is left out.

r[types.struct.tuple.pattern]
`Name(p0, .., pn)` takes a tuple struct apart in a pattern, in `let` and in
`match`. `..` stands for any number of fields not named, at most once.
Each field is bound by the pattern's mode, as for a struct pattern.

r[types.struct.tuple.constructor]
Where a function pointer type is expected, the name of a tuple struct whose
fields are all runtime fields, with every type parameter given, is the
address of its constructor, of type `fn(T0, .., Tn) -> Name<..>`
([fn.pointer.from](04-functions.md)). A tuple struct with a logical, proof
or permission field has no such constructor.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `types.struct` | "A struct has named fields" reads "A struct has named fields, or positional fields ([types.struct.tuple](27-proposed-tuple-structs.md)) for a tuple struct" |
| `perm.record` | "`struct Name(index: T) { .. }` is rejected" is unchanged; `struct Name(T, ..);` is a tuple struct |
| `elab.table` | A new row: a tuple struct is a core struct whose fields are named `0`, `1`, ..; its literal, pattern and field paths are those of that struct, and its constructor is a generated function |
