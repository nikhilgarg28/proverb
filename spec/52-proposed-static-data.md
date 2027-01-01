# 52. Static data (RFC 0052)

**Every rule in this chapter comes from
[RFC 0052](../design/rfcs/0052-static-data.md), which the owner accepted
on 2026-12-10. None is implemented.** The existing rules listed at the end
of this chapter are revised as the table there says; where the two
differ, the table wins until the text of those chapters is edited. The
`types.class.` rules and the `types.static` rules move to chapter 2 when
that edit is made.

`mod.prelude` gains "| `Structural` | `std::cmp` |". The table of
[chapter 16](16-modules.md) takes the row when it is next revised.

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

A struct or enum may declare it only if the type of every field has it
or is a type parameter of the declaration, the type is not `!Discard`,
and the type has no implementation of `Drop`. A generic type that
declares it has it for exactly the instantiations in which the type of
every field does, as `Discard` is decided
([types.class.discard.param](02-types.md)); no bound is written on the
parameter. No other type has it: not `Ptr<T>`, a permission, a proof, a
logical type, a function pointer, a closure, a union or a collection
that owns memory. So a struct with a proof field or a logical field is
not `Literal`, and a refined type cannot yet be the type of a constant
or a static. `Literal` is derived by the compiler as `Copy` is
([types.class.derive.compiler](02-types.md)), and may be written as a
bound.

```
#[derive(Literal)]
struct Version { major: u32, minor: u32, name: Static<str> }      // accept

#[derive(Literal)]
struct Cursor { at: Ptr<u8> }       // reject: types.class.literal
```

r[types.class.structural]
`Structural` is the trait of types for which three things coincide:
`==` when the program runs, `==` of the models, and `===` of the
snapshots. Two values are equal exactly when they are the same value,
part for part. `PartialEq` already ties the first to the second
(`r <==> self == other`); `Structural` adds the third as a law
([gen.trait.laws](07-generics.md)):

```
trait Structural: Eq {
    logic fn identical(a: Snap<Self>, b: Snap<Self>, h: @(Self::model(a) == Self::model(b)))
        -> @(a === b);
}
```

The other direction is the reflexivity `Eq` has. An implementation
proves the law once, where it is written; nothing is proved where the
type is used. The standard library implements `Structural` for the
integer types, `bool`, `char` and `()`; for a tuple of 1 to 12
components and an array whose element types implement it (a tuple of
more than 12 components has no `Eq`, so it has no `Structural` either,
[gen.std.tuple-impl](07-generics.md)); for `str`, and `[T]` when `T` implements
it; and for `Static<T>` when `T` does
([types.static](#the-type-static)).

`#[derive(Structural)]` on a struct or enum writes the implementation
and its proof from the laws of the fields. It applies when the type
implements `Eq`, the type of every field implements `Structural` or is
a type parameter of the declaration, and the type's model is the
structural model ([types.logical.model.structural](02-types.md)) with
its relations derived ([gen.derive.model.relations](07-generics.md)).
For a generic type the derived implementation is bounded by
`Structural` on each parameter used in a field. A type the derive does
not apply to, such as one with a hand-written model, may implement
`Structural` by writing the proof. The law cannot be proved for a type
whose model leaves a part out, nor for a float type, where `0.0 == -0.0`
and the snapshots differ. A function pointer and a closure have no
`Eq`. `Structural` may be written as a bound. It is independent of
`Literal`: neither implies the other.

```
#[derive(Model, PartialEq, Eq, Literal, Structural)]
#[model(derive(PartialEquiv, Equiv))]
enum Level { Off, On(u8) }                          // accept

fn same<T: Structural>(a: &T, b: &T) -> bool { *a == *b }
// same(&x, &y) with x, y: f64                      // reject: `f64` is not `Structural`
```

## The type `Static`

r[types.static]
`Static<T>` is a handle to one value of type `T` that is in the compiled
program: the value exists for the whole run, is never written and is
never freed. `T` implements `Literal` and is not itself a proof. `T` may be `str` or `[U]`: a
type parameter stands for `str` or `[U]` only in the declaration of
`Static` and in its own implementations and members, where it appears
as the argument of `Static` or `StaticAt`, in a mode (`&T`), and as the
target of `Deref`; nowhere else is a stored value of an unsized type
formed. A type parameter of any other declaration stands only for a sized
type: giving it `str` or `[U]` is rejected (P0263), whether the argument is
written or inferred. Code generic over handles to text names
`Static<str>`. The handle is an address, and a length when `T` is `str` or `[U]`. It is `Copy` and
`Literal`, and it is `Structural` when `T` is. Its model is the model of
the value it refers to. It is declared in `std::mem` and is in the
prelude; its fields are not visible.

`==`, ordering and hashing on `Static<T>` are those of `T`, applied to
the values referred to; the addresses are not compared. The snapshot of
a `Static<T>` is the snapshot of the value it refers to, and the address
is no part of it: no permission is stated about that address and no rule
reasons about it, so the logic identifies the handle with the value.
That is what lets `Static<T>` meet the law of `Structural`. It is the one
exception to `types.logical.snapshot`, which otherwise keeps every field,
and Core keeps it by making the handle a type of its own: `Static<T>` is
the Core type `static T`, whose snapshot type is `Snap T`; the address
exists in the value at run time only. The address
`as_ptr` returns ([types.static.read](#the-type-static)) is known to the
logic only through the `StaticAt` fact it comes with. In memory a handle and
its value are told apart by their types: the record of a cell holds the exact
type of what is in it ([mach.type](166-proposed-exact-types.md)). The compiler may
keep two values with the same representation once, so whether two
handles formed from different expressions share an address is not
specified, and nothing proves that two distinct statics or placed
constants have different addresses (`core.dyn.static` gives each a
block; a backend may still keep equal data once). A cyclic structure cannot be built: the initializer of a
static does not name that static, directly or through other statics.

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
  `Static<[U]>`. A `static mut` is not such an item: its storage is
  written, and it never has a handle. A shared static has none either
  ([static.shared](134-proposed-threads.md)).

A constant expression is evaluated when the program is compiled and its
value is placed in the compiled program. The name of a static yields a
handle to that static. No other expression forms a `Static<T>`: a value
computed when the program runs is never one.

The expected type is known where the language already passes one down to
a literal ([text.lit.trait](15-text.md)): a `let`, constant or static
with a written type, a field of a struct or enum literal, an element of
an array or tuple literal whose own expected type is known, an argument
of a call, a returned value, and the last expression of a block or of
each arm of an `if` or `match` in such a position. The rule applies only
when the expected type is `Static<T>` with `T` fully known before the
expression is looked at. Where `T` is a type parameter still to be
inferred, nothing is formed and the expression has its own type. An
expression whose own type is already the expected `Static<T>` is that
value, and nothing is formed.

A constant expression that mentions a type parameter or a constant
parameter of the enclosing function does not form a handle, since it has
no single value when the program is compiled.

The model of the handle is the model of the value written. For a
`Static<[U]>` formed from an array of length `N` it is a sequence of
length `N`, and for one formed from the name of a static it is the model
of that static's initializer, so the logic knows the contents and the
length.

```
static PRIMES: [u32; 4] = [2, 3, 5, 7];

let a: Static<str> = "out of range";        // accept
let b: Static<[u32]> = PRIMES;              // accept
let c: Static<(u8, bool)> = (1, true);      // accept
fn f(n: u32) { let d: Static<u32> = n; }    // reject: `n` is not a constant expression

static mut COUNT: u32 = 0;
let e: Static<u32> = COUNT;                 // reject: a `static mut` has no handle

fn g<T: Literal>(x: Static<T>) {}
g(c);                                       // accept: `c` is already a `Static<(u8, bool)>`
g(a);                                       // reject: `T` would be `str`, and only `Static`'s own items take an unsized type
g(PRIMES);                                  // reject: `T` is not known, and `[u32; 4]` is not a `Static<T>`
```

r[types.static.read]
The value a `Static<T>` refers to is read with no permission, anywhere,
for as long as the program runs. `get` yields its place, and the place
does not borrow the handle. `Static<T>` implements `Deref`, so members of
`T` that take `&self` are reached with a dot
([ops.deref.dot](06-operations.md)); a member of the handle's own
(`get`, `as_ptr`) is preferred, so a member of `T` with one of those
names is reached as `h.get().m()`. The place is never written:
`Static<T>` does not implement `DerefMut`, and an assignment through a
handle is rejected as a write to a static is
([static.read](03-values-and-places.md)).

`as_ptr` gives the address, for code that hands static data to C or
builds its own type over it. It is defined for text and slices only:
`Static<str>` gives a `Ptr<u8>` to the first byte and `Static<[U]>` a
`Ptr<U>` to the first element, each with the `StaticAt` fact
([text.static](15-text.md)). The two impls have distinct heads (`str`
and `[U]` never unify), so they do not overlap. A handle to a sized
value has no `as_ptr`: no generic signature can return a `Ptr` to an
arbitrary `T` without forming `Ptr<str>`, and a sized value that C must
see is a one-element slice. For an empty text or slice the pointer is
still not null and is aligned for the element type; it refers to no
element, and its `StaticAt` fact is over the empty sequence, so nothing is
read through it and C receives a valid pointer with a length of zero. Two
handles that compare equal may or may not give the same address.

```
impl<T: Literal> Static<T> {
    fn get(self) -> (r: &T)
        gives(@(snap!(r) === snap!(self)));
}
impl<U: Literal> Static<[U]> {
    fn as_ptr(self) -> (p: Ptr<U>)
        gives(@(StaticAt<[U]>(p.addr, model!(self))));
}
impl Static<str> {
    fn as_ptr(self) -> (p: Ptr<u8>)
        gives(@(StaticAt<str>(p.addr, model!(self))));
}

fn name_of(f: Field) -> &str { f.name.get() }       // accept: the place outlives `f`
```

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `static.class` | The type of a `static` item is sized and implements `Literal`. A `Literal` type is `Discard` and has no `Drop`, so a static still holds no permission and no linear value, and nothing is lost by never dropping it. The type of a `static mut` item is sized and implements `Discard`, as today: its storage is written when the program runs and no handle to it is ever formed, so `static mut HEAD: Option<Ptr<Node>> = None;` stays legal. A type that is `!Discard` is reported as that (P0227) before the missing `Literal` |
| `const.item` | "`T` is plain data" becomes "`T` is sized and implements `Literal`". A struct or enum used as the type of a constant declares `#[derive(Literal)]` |
| `const.expr` | Inside a constant expression, where a `Static<T>` is expected, a constant expression of type `T` or the name of a static may be written (`types.static.form`). So the initializer of a constant or a static may hold handles. Naming a static in any other way stays outside constant expressions |
| `const.use` | A use of a constant whose type holds a `Static<T>` copies the handle; the data it refers to is placed once |
| `text.static` | The proposition is renamed and takes the type of the value: `StaticAt<T>(a, v)` says that a value of type `T` whose model is `v` is at address `a`, is never written and is never freed. It holds for string and byte literals, for constant expressions placed by `types.static.form`, and for `static` items that are not `static mut`. A program gets it from `as_ptr` ([types.static.read](#the-type-static)) and from nowhere else. `static_bytes` is `Static<[u8]>::get` |
| `text.lit.trait` | The trait is renamed `FromStatic`, since `Literal` now names the class, and is declared in `std::text`; it is not in the prelude, so an implementation imports it, and its method takes the handle: `fn from_static(s: Static<str>) -> Self`. A string literal may stand where a type that implements `FromStatic` is expected; the compiler forms the `Static<str>` by `types.static.form` and calls `from_static`. An implementation that needs the address, as `CStr` does, calls `s.as_ptr()`. `StaticStr` is removed: it is `Static<str>` |
| `builtin.assert` | The optional message is "an f-literal or an expression expected to have type `Static<str>`". The two programs of `litmus-packages/code-organization` that import `std::text::StaticStr` (`assert-borrow.reject`, `assert-evaluation.accept`) write `Static<str>` instead, with the same outcomes. They are edited by the build that removes `StaticStr`, under the expectation-change label, not in this PR |
| `text.str`, `types.slice` | "`str` is used as `&str` and `&mut str`" and "`[T]` exists only behind a borrow" gain "or as the argument of `Static`" |
| `types.class.derive.compiler` | The list of classes the compiler derives gains `Literal`. `Structural` is a trait with a law, not a class; its derive is provided with it |
| `mod.prelude`, `mod.std.builtin` | The prelude gains `Static`, `Literal` and `Structural`; `Static` is declared in `std::mem` and is known to the compiler for `types.static.form` |
| `fn.accessor.origin`, `core.check.accessor-def` | The list of roots gains "the value a `Static<T>` refers to" |
| `core.ctx.unsized` | A place of type `[T]` or `str` may also be the place `Static<T>::get` yields |
| `core.dyn.static` | "a block for each static and each `static mut`" becomes "a block for each static, each `static mut` and each constant placed by `types.static.form`". A value of type `static T` is the address of such a block, with its length where `T` is unsized; an empty text or slice has a non-null address aligned for its element type and no bytes |
| `core.syntax.types` | Gains `static T`: a handle to a value of type `T` in the compiled program, `T` sized, `str` or `[U]`. It is not a struct: its run-time value is an address, with a length where `T` is unsized, and `Snap (static T)` is `Snap T`, so the address is in no snapshot. It is formed by `&static p` and read by `static_get`, which `get` calls ([core.check.static-addr](13-core.md)). `as_ptr` is a trusted function of `std::mem`, as `static_bytes` is today, and it alone gives the `StaticAt` fact. The surface `Static<T>` of `std::mem` is this type, as `Ptr<T>` is `Ptr T`. The Lean model gains the type first |
| `types.logical.snapshot` | Adds: "a `Static<T>` snapshots to the snapshot of the value it refers to; its address is no part of it". This is the only type whose snapshot leaves out part of its run-time value; Core keeps it by `core.syntax.types` |
| `types.decl.finite`, `gen.any.layout` | "A pointer and a function type hold nothing inline" gains "a `Static`". So a type may lead to itself through a handle |
| `core.any.construct` | Each `Ci` is a sized type. It says so because the core itself does not tell `[T]` and `str` from sized types where a type parameter stands |
| `core.type.logical`, `types.logical.model.structural` | `Snap` of a `static T` is `Snap T`, and its model is the model of `T` |
| `types.snapshot.size` | "`Snap<X>` is read as `X`" gains "and so is `Static<X>`" |
| `types.param.type` | Adds: "a type argument is sized, except for the parameter of `Static` and `StaticAt` in their own declarations, implementations and members" (P0263) |
| `trust.base`, and the row `trusted.static-fact` of `design/TRUST.md` | "the `Static` fact of literals and constants" becomes "the `StaticAt` fact of literals, placed constants and statics, which only `as_ptr` gives". What is assumed grows: today the fact covers bytes of literals and is used by one trusted function over `[u8]`; after this RFC it covers a value of any `Literal` type at its address, in the layout the compiler gives that type, and the trusted `static_get`, which `Static<T>::get` calls, reads it for every such `T` with no fact, since only `&static p` and the program's data make a handle ([core.check.static-addr](13-core.md)). The compiler must place the value so that the place `get` yields has the value that the handle has in proofs, and the model the fact states, including that a `str` is valid text |

`values.modes.syntax` and `values.second-class` are unchanged and are what
this chapter relies on: `&T` and `&mut T` are modes that lend a place, and
are never the type of a field, a local or a type argument. A stored
reference is a `Static<T>`, or a `Ref<k, T>` of the lifetimes library
(chapter 10).
