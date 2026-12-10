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
`Structural` is the class of types whose equality is the equality of
their parts, all the way down: two values are equal exactly when they
have the same variant and their fields are equal, and that is also when
their models are the same. A `Structural` type implements `Eq`, and so
`PartialEq`: the bound `T: Structural` allows `==` on `T`. These types
have it:

- the integer types, `bool`, `char` and `()`;
- a tuple or an array whose element types have it;
- `str`, and `[T]` when `T` has it;
- `Static<T>` when `T` has it;
- a struct or enum that declares it with `#[derive(Structural)]`.

A struct or enum may declare it only if

- the type of every field has it or is a type parameter of the
  declaration;
- its model is the structural model
  ([types.logical.model.structural](02-types.md)), with the model's own
  relations derived by `#[model(derive(PartialEquiv, Equiv))]`
  ([gen.derive.model.relations](07-generics.md)); and
- it implements `Eq`, by a derive or by a written implementation.

No further proof is asked for. `PartialEq::eq` gives
`r <==> self == other`, where `==` is equality of the models, and
equality of structural models is equality of the parts; so an `eq` that
meets its contract, however it is written, is equality of the parts. A
type whose model is written by hand cannot declare `Structural`: such a
model may leave a part out.

A generic type that declares it has it for exactly the instantiations in
which the type of every field does. No other type has it: not a float type, `Ptr<T>`, a function
pointer or a closure. `Structural` is derived by the compiler and may be
written as a bound. It is independent of `Literal`: neither implies the
other.

```
#[derive(Model, PartialEq, Eq, Literal, Structural)]
#[model(derive(PartialEquiv, Equiv))]
enum Level { Off, On(u8) }                          // accept

fn same<T: Structural>(a: &T, b: &T) -> bool { a == b }
// same(&x, &y) with x, y: f64                      // reject: `f64` is not `Structural`
```

## The type `Static`

r[types.static]
`Static<T>` is a handle to one value of type `T` that is in the compiled
program: the value exists for the whole run, is never written and is
never freed. `T` implements `Literal`. `T` may be `str` or `[U]`: the
argument of `Static` and a mode are the only places an unsized type is
written, and a type parameter stands for `str` or `[U]` only where it is
used as the argument of `Static` and as the target of its `Deref`. The
handle is
an address, and a length when `T` is `str` or `[U]`. It is `Copy` and
`Literal`, and it is `Structural` when `T` is. Its model is the model of
the value it refers to. It is declared in `std::mem` and is in the
prelude; its fields are not visible.

`==`, ordering and hashing on `Static<T>` are those of `T`, applied to
the values referred to; the addresses are not compared. The compiler may
keep two values with the same representation once, so whether two
handles formed from different expressions share an address is not
specified. A cyclic structure cannot be built: the initializer of a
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
  written, and it never has a handle.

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
g(a);                                       // accept: `a` is already a `Static<str>`
g(PRIMES);                                  // reject: `T` is not known, and `[u32; 4]` is not a `Static<T>`
```

r[types.static.read]
The value a `Static<T>` refers to is read with no permission, anywhere,
for as long as the program runs. `get` yields its place, and the place
does not borrow the handle. `Static<T>` implements `Deref`, so members of
`T` that take `&self` are reached with a dot
([ops.deref.dot](06-operations.md)). The place is never written:
`Static<T>` does not implement `DerefMut`, and an assignment through a
handle is rejected as a write to a static is
([static.read](03-values-and-places.md)).

`as_ptr` gives the address, for code that hands static data to C or
builds its own type over it. The result is a `Ptr<T>`, or a `Ptr<U>` to
the first element for `Static<[U]>` and a `Ptr<u8>` for `Static<str>`,
and comes with the `StaticAt` fact ([text.static](15-text.md)). Two
handles that compare equal may or may not give the same address.

```
impl<T: Literal> Static<T> {
    fn get(self) -> (r: &T)
        gives(@(r === model!(self)));
    fn as_ptr(self) -> (p: Ptr<T>)
        gives(@(StaticAt<T>(p.addr, model!(self))));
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
| `text.static` | The proposition is renamed and takes the type of the value: `StaticAt<T>(a, v)` says that a value of type `T` whose model is `v` is at address `a`, is never written and is never freed. The compiler creates it for string and byte literals, for constant expressions placed by `types.static.form`, and for `static` items that are not `static mut`. `static_bytes` is `Static<[u8]>::get` |
| `text.lit.trait` | The trait is renamed `FromStatic`, since `Literal` now names the class, and its method takes the handle: `fn from_static(s: Static<str>) -> Self`. A string literal may stand where a type that implements `FromStatic` is expected; the compiler forms the `Static<str>` by `types.static.form` and calls `from_static`. An implementation that needs the address, as `CStr` does, calls `s.as_ptr()`. `StaticStr` is removed: it is `Static<str>` |
| `builtin.assert` | The optional message is "an f-literal or an expression expected to have type `Static<str>`". The two programs of `litmus-packages/code-organization` that import `std::text::StaticStr` (`assert-borrow.reject`, `assert-evaluation.accept`) write `Static<str>` instead, with the same outcomes. They are edited by the build that removes `StaticStr`, under the expectation-change label, not in this PR |
| `text.str`, `types.slice` | "`str` is used as `&str` and `&mut str`" and "`[T]` exists only behind a borrow" gain "or as the argument of `Static`" |
| `types.class.derive.compiler` | The list of classes the compiler derives gains `Literal` and `Structural` |
| `mod.prelude`, `mod.std.builtin` | The prelude gains `Static`, `Literal` and `Structural`; `Static` is declared in `std::mem` and is known to the compiler for `types.static.form` |
| `fn.accessor.origin`, `core.check.accessor-def` | The list of roots gains "the value a `Static<T>` refers to" |
| `core.ctx.unsized` | A place of type `[T]` or `str` may also be the place `Static<T>::get` yields |
| `core.dyn.static` | "a block for each static and each `static mut`" becomes "a block for each static, each `static mut` and each constant placed by `types.static.form`". In Core a `Static<T>` is an ordinary struct of `std::mem` holding an address, and a length where `T` is unsized; forming one is an address constant together with its `StaticAt` fact; `get` and `as_ptr` are trusted functions of `std::mem`, as `static_bytes` is today. Core gains no new form |
| `trust.base`, and the row `trusted.static-fact` of `design/TRUST.md` | "the `Static` fact of literals and constants" becomes "the `StaticAt` fact of literals, placed constants and statics". What is assumed grows: today the fact covers bytes of literals and is used by one trusted function over `[u8]`; after this RFC it covers a value of any `Literal` type at its address, in the layout the compiler gives that type, and the trusted `Static<T>::get` reads it for every such `T`. The compiler must place the value so that the place `get` yields has the model the fact states, including that a `str` is valid text |

`values.modes.syntax` and `values.second-class` are unchanged and are what
this chapter relies on: `&T` and `&mut T` are modes that lend a place, and
are never the type of a field, a local or a type argument. A stored
reference is a `Static<T>`, or a `Ref<k, T>` of the lifetimes library
(chapter 10).
