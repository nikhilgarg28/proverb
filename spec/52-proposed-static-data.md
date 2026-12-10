# 52. Proposed: static data (RFC 0052)

**Every rule in this chapter is proposed by
[RFC 0052](../design/rfcs/0052-static-data.md). None is accepted and none
is implemented.** If the RFC is accepted, the `types.class.` rules and the
`types.static` rules move to chapter 2, and the existing rules listed at
the end of this chapter are revised as it says.

## Two classes

r[types.class.literal]
`Literal` is the class of types whose values can be written out in full
when the program is compiled, so that a value can be placed in the
compiled program and read there. These types have it:

- the integer types, `bool`, `char`, the float types and `()`;
- a tuple or an array whose element types have it;
- `str`, and `[T]` when `T` has it;
- `Static<T>` ([types.static](#the-type-static));
- a struct or enum that declares it with `#[derive(Literal)]`.

A struct or enum may declare it only if the type of every field has it,
the type is not `!Discard`, and the type has no implementation of `Drop`.
A generic type that declares it has it for exactly the instantiations in
which every field's type does. No other type has it: not `Ptr<T>`, a
permission, a proof, a logical type, a function pointer, a closure, a
union or a collection that owns memory. `Literal` is derived by the
compiler as `Copy` is ([types.class.derive.compiler](02-types.md)), and
may be written as a bound.

```
#[derive(Literal)]
struct Version { major: u32, minor: u32, name: Static<str> }      // accept

#[derive(Literal)]
struct Cursor { at: Ptr<u8> }       // reject: types.class.literal
```

r[types.class.structural]
`Structural` is the class of types whose equality is the equality of
their parts, all the way down: two values are equal exactly when they
have the same variant and their fields are equal, and that is also when
their models are the same. These types have it:

- the integer types, `bool`, `char` and `()`;
- a tuple or an array whose element types have it;
- `str`, and `[T]` when `T` has it;
- `Static<T>` when `T` has it;
- a struct or enum that declares it with `#[derive(Structural)]`.

A struct or enum may declare it only if the type of every field has it,
its `PartialEq` and `Eq` are derived in the same derive list, and its
model is the structural model
([types.logical.model.structural](02-types.md)). A generic type that
declares it has it for exactly the instantiations in which every field's
type does. No other type has it: not a float type, `Ptr<T>`, a function
pointer or a closure. `Structural` is derived by the compiler and may be
written as a bound. It is independent of `Literal`: neither implies the
other.

```
#[derive(PartialEq, Eq, Literal, Structural)]
enum Level { Off, On(u8) }                // accept

#[derive(PartialEq, Eq, Structural)]
struct Sample { at: u64, value: f64 }               // reject: types.class.structural
```

## The type `Static`

r[types.static]
`Static<T>` is a handle to one value of type `T` that is in the compiled
program: the value exists for the whole run, is never written and is
never freed. `T` implements `Literal`. `T` may be `str` or `[U]`; this
and a mode are the only places an unsized type is written. The handle is
an address, and a length when `T` is `str` or `[U]`. It is `Copy` and
`Literal`, and it is `Structural` when `T` is. Its model is the model of
the value it refers to. It is declared in `std::mem` and is in the
prelude; its fields are not visible.

`==`, ordering and hashing on `Static<T>` are those of `T`, applied to
the values referred to. No operation gives the address, so the compiler
may keep equal data once.

```
#[derive(Copy, Literal)]
struct Field { name: Static<str>, offset: u32 }     // accept: no `&` in a field type

struct Bad { p: Static<Ptr<u8>> }                   // reject: `Ptr<u8>` is not `Literal`
```

r[types.static.form]
A `Static<T>` is formed in one way. Where a value of type `Static<T>` is
expected, there may be written

- a constant expression ([const.expr](03-values-and-places.md)) of type
  `T`, which includes a string literal for `Static<str>`;
- an array constant expression of type `[U; N]`, for `Static<[U]>`;
- the name of a `static` item of type `T`, or of type `[U; N]` for
  `Static<[U]>`.

A constant expression is evaluated when the program is compiled and its
value is placed in the compiled program. The name of a static yields a
handle to that static. No other expression forms a `Static<T>`: a value
computed when the program runs is never one.

```
static PRIMES: [u32; 4] = [2, 3, 5, 7];

let a: Static<str> = "out of range";        // accept
let b: Static<[u32]> = PRIMES;              // accept
let c: Static<(u8, bool)> = (1, true);      // accept
fn f(n: u32) { let d: Static<u32> = n; }    // reject: `n` is not a constant expression
```

r[types.static.read]
The value a `Static<T>` refers to is read with no permission, anywhere,
for as long as the program runs. `get` yields its place, and the place
does not borrow the handle. `Static<T>` implements `Deref`, so members of
`T` that take `&self` are reached with a dot
([ops.deref.dot](06-operations.md)). The place is never written.

```
impl<T: Literal> Static<T> {
    fn get(self) -> (r: &T)
        gives(@(r === model(self)));
}

fn name_of(f: Field) -> &str { f.name.get() }       // accept: the place outlives `f`
```

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `static.class` | The type of a `static` or `static mut` item is sized and implements `Literal`. A `Literal` type is `Discard` and has no `Drop`, so a static still holds no permission and no linear value, and nothing is lost by never dropping it |
| `const.item` | "`T` is plain data" becomes "`T` is sized and implements `Literal`". A struct or enum used as the type of a constant declares `#[derive(Literal)]` |
| `text.static` | The proposition is renamed and takes the type of the value: `StaticAt<T>(a, v)` says that a value of type `T` whose model is `v` is at address `a`, is never written and is never freed. The compiler creates it for string and byte literals, for constant expressions placed by `types.static.form`, and for `static` items. `static_bytes` is `Static<[u8]>::get` |
| `text.lit.trait` | The trait is renamed `FromStatic`, since `Literal` now names the class, and its method takes the handle: `fn from_static(s: Static<str>) -> Self`. A string literal may stand where a type that implements `FromStatic` is expected; the compiler forms the `Static<str>` by `types.static.form` and calls `from_static`. `StaticStr` is removed: it is `Static<str>` |
| `text.str`, `types.slice` | "`str` is used as `&str` and `&mut str`" and "`[T]` exists only behind a borrow" gain "or as the argument of `Static`" |
| `fn.accessor.origin` | The list of roots gains "the value a `Static<T>` refers to" |
| `trust.base` | "the `Static` fact of literals and constants" becomes "the `StaticAt` fact of literals, placed constants and statics". Nothing is added to the trusted base: a static is already read with no permission (`static.read`) |

`values.modes.syntax` and `values.second-class` are unchanged and are what
this chapter relies on: `&T` and `&mut T` are modes that lend a place, and
are never the type of a field, a local or a type argument. A stored
reference is a `Static<T>`, or a `Ref<k, T>` of the lifetimes library
(chapter 10).
