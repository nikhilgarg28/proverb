# 162. Proposed: `Copy` for generic types (RFC 0162)

**This chapter is proposed in [RFC 0162](../design/rfcs/0162-copy-for-generic-types.md) and is not
accepted.** It lets a generic type be `Copy` for some arguments and not for others, as
[types.class.discard.param](02-types.md) does for `Discard`.

r[types.class.copy.param]
A struct, enum or union declared `Copy` is `Copy` for exactly the arguments at which each of its fields is. For
other arguments its values are used as those of a type that is not declared `Copy`.

A type parameter is `Copy` where it is bounded so ([types.param.copy](17-generic-declarations.md)), and an abstract
associated type where its declaration says so ([gen.assoc.copy](17-generic-declarations.md)). In a generic body
nothing else counts.

The declaration is an error if a field would not be `Copy` even with every type parameter, and every associated
type of one, taken as `Copy`.

```
#[derive(Copy)]
enum Option<T: ?Discard> { Some(T), None }      // Option<u32> is Copy; Option<Box<u32>> is moved
```

The standard `Option` and `Result` are declared `Copy`.

## Revisions

`types.class.copy`: "All its fields must be `Copy`" becomes "It is `Copy` where all its fields are
(`types.class.copy.param`)". The rest stays: no field is a permission, and a type declared `Copy` is not declared
`!Discard` and does not implement `Drop`, for any arguments. A type declared `Copy` is `Discard` where it is `Copy`,
and elsewhere as `types.class.discard.param` says.
