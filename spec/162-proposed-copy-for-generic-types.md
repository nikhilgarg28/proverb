# 162. Proposed: `Copy` for generic types (RFC 0162)

**This chapter is from [RFC 0162](../design/rfcs/0162-copy-for-generic-types.md), which the owner accepted on
2026-12-26.** It lets a generic type be `Copy` for some arguments and not for others, as
[types.class.discard.param](02-types.md) does for `Discard`.

r[types.class.copy.param]
A struct, enum or union declared `Copy` is `Copy` for exactly the arguments at which each of its fields is. For
other arguments its values are used as those of a type that is not declared `Copy`. Whether a field is `Copy` goes
by its type:

- A type parameter is `Copy` where its bounds say so ([types.param.copy](17-generic-declarations.md)). An abstract
  associated type is where its declaration or a known type equality says so
  ([gen.assoc.copy](17-generic-declarations.md)). What the callers of a generic body pass does not count.
- A field of a logical type, such as `ModelOf<T>`, `Snap<T>` or a proof, is `Copy` for every `T`. It holds nothing.
- A permission never is, whether the declaration names it or an argument is one.
- Where a type contains itself, that field is taken as `Copy`. The other fields decide.

The declaration is an error if a field would not be `Copy` even with every type parameter, and every associated
type of one, taken as `Copy`. In a type that is not `Logical` itself, a field whose type is a parameter
bounded `Logical` stays an error.

```
#[derive(Copy)]
enum Option<T: ?Discard> { Some(T), None }      // Option<u32> is Copy; Option<Box<u32>> is moved
```

The standard `Option` and `Result` are declared `Copy`.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `types.class.copy` | "All its fields must be `Copy` and none may be a permission" becomes "It is `Copy` where all its fields are, by `types.class.copy.param`". A type declared `Copy` is `Discard` where it is `Copy`, and elsewhere by `types.class.discard.param`, which counts for a union too. The rest stays: it is not declared `!Discard`, and has no `drop` of its own for any arguments |
| `types.class.copy`, as [chapter 49](49-proposed-drop-contracts.md) revises it | The `Drop` that such a type does not have is one of its own. It may derive `Drop`, as `Option` and `Result` do there. That `drop` is for the arguments at which the type is not `Copy` |
| `core.check.copy` and the definition of *Copy* in [chapter 13](13-core.md) | "A struct or enum declared `Copy`" includes a union. "With a `Drop` implementation" means one of its own |
| `mod.spec.fields` | Whether an instance is `Copy` is one more fact that depends on hidden fields |
