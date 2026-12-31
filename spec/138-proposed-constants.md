# 138. Proposed: constants (RFC 0138)

**Every rule in this chapter is from
[RFC 0138](../design/rfcs/0138-constants.md), which the owner accepted on 2026-12-25. It is not built on main yet.**
Rules marked "revised" replace their namesakes in chapters 2, 3, 7, 15, 17, 23, 31 and 52. Those
chapters keep their text until the build.

A *constant* here is what a `const` declares. It is a *run-time constant*
if its type is a run-time type and a *logical constant* if its type is
logical. The rules for logical constants are `const.logical`,
`const.logical.expr` and `const.logical.index` of RFC 0094. This chapter
only says that they hold in every place where a constant may be declared.

## Where a constant may be declared

`const.item`, revised: `const NAME: T = e;` declares a constant. `T` is
logical, or it is `Literal`
([types.class.literal](52-proposed-static-data.md)) and sized. A constant for
text has the type `Static<str>`, and `str` as its type is an error that says so. A constant may be declared in a module, in the
block of a body (`const.local`), in an `impl` (`const.impl`) and in a trait
(`const.trait`). What it means does not depend on the place, except for
which names `e` and `T` may use.

```
pub const BLOCK: usize = 4096;
const NAME: Static<str> = "north";
const PRIMES: [u32; 4] = [2, 3, 5, 7];
const DEPTH: Nat = 64;                                // logical: only proofs see it
```

r[const.local]
A constant or a `static` may be declared in a block. It is in scope in the
whole block ([mod.names.block](16-modules.md)). Its type and initializer
name no local variable, no parameter and no generic parameter that is in
scope there, of the function or of the block around it, whether by name or
through `Self`. So it has one value, the same at every call. A `static mut` is declared only in a module.

```
fn mix(x: u32) -> u32 {
    const POLY: u32 = 0xEDB8_8320;
    x ^ POLY                                          // accept
}
fn wide<T>(n: usize) -> usize {
    const M: usize = n;                               // reject: const.local (a parameter)
    const S: usize = size_of<T>();                    // reject: const.local (a generic parameter)
    0
}
```

r[const.impl]
An `impl` without a trait may declare constants. A constant `NAME` of an
`impl` for the type `S` is named `S::NAME`, and `Self::NAME` in the
block. It has a visibility, as a method has. A type has one constant of
each name, as it has one method of each name
([mod.method.clash](16-modules.md)): a second one is an error, also in an
`impl` for other arguments of the same type. So is a constant with the name
of a function of the type or of one of its variants.

The type and initializer may name the parameters of the block. Such a
constant has a value for each choice of them. It is checked once, where it
is declared, as a function of the block is: every operation in it is
proved to succeed for all values of the parameters that the bounds of the
block allow.

```
impl<const N: usize> Ring<N> {
    pub const HALF: usize = N / 2;                    // accept: Ring<64>::HALF is 32
    pub const BITS: usize = N * 8;                    // reject: const.impl (overflows for a large N)
}
impl W<u32> { const K: u32 = 1; }
impl W<u64> { const K: u32 = 2; }                     // reject: const.impl (`W` already has a constant `K`)
```

r[const.impl.projected]
In the initializer of a constant of an implementation, or of a trait's default, no constant is
named by a path with an associated type of a type parameter in it or, in a default, of
`Self`. It counts anywhere in the path: `C::Unsigned::BITS`, `Pad<C::Unsigned>::SIZE` and
`<Pt as Helper<C::Unsigned>>::H` all have one. A type parameter that a bound sets equal to an
associated type counts as one. The same holds for the constants of known implementations that the
initializer names, with the arguments put in. Function bodies, contracts and
types may name such constants, and so may an initializer where the implementation is known.

```
impl<C: Int> Int for Wide<C> { const BITS: u32 = C::BITS; .. }                 // accept
impl<C: Int> Int for Wide<C> { const BITS: u32 = C::Unsigned::BITS; .. }       // reject: const.impl.projected
```

r[const.trait]
A trait may declare a constant, `const NAME: T;`, or one with a default,
`const NAME: T = e;`. (`gen.trait` gains constants among a trait's
members.) An implementation gives each constant that has no
default, and may give one that has. It declares the same type and gives no
constant that the trait does not declare. `T` and `e` may name `Self`, the
parameters of the trait and its other constants, if the bounds of the
trait make `T` sized and `Literal`, as `where Self: Literal` does for a
constant of type `Self`. A default is checked once, with `Self`
abstract, as the body of a default method is
([gen.trait.default](07-generics.md)).

`syntax.item`, revised in one production: a `const` directly in a trait may
leave out its value, ``const = `const` name `:` type (`=` expr)? `;` ``.
Anywhere else that is a syntax error.

`S::NAME` names the constant of a type `S`. If `S` also has a constant, a
function or a variant `NAME` of its own, that one is meant; if two traits
give it one, the name is ambiguous. `<S as Tr>::NAME` names the constant of a given trait
([gen.member.qualified](17-generic-declarations.md)).

Where the implementation is known, so is the value. Where `S` is a type
parameter, the constant is a value of its type, the same at every use, and
nothing else is known of it. In particular, a default is not known to be the value. A
trait states a condition on its constants with a law
([gen.trait.laws](07-generics.md)). A trait value
([chapter 23](23-trait-values.md)) carries the constants of its trait as it
carries the functions.

```
trait Cipher {
    const BLOCK: usize;
    const ROUNDS: u32 = 10;
    logic fn block_ok() -> @(Self::BLOCK > 0 && Self::BLOCK <= 4096);
}
impl Cipher for Aes {
    const BLOCK: usize = 16;
    logic fn block_ok() -> @(Self::BLOCK > 0 && Self::BLOCK <= 4096) { _ }
}

fn two<C: Cipher>() -> usize {
    let h = C::block_ok();
    C::BLOCK * 2                                      // accept: at most 8192
}
fn ten<C: Cipher>() -> (r: u32) gives(@(r === 10)) { C::ROUNDS }    // reject: const.trait
```

r[const.logical.place]
A logical constant may be declared in each of these places, with the names
that place allows. In a trait, `const CAP: Nat;` is what
`logic fn cap() -> Nat;` is, written without parentheses.

## Initializers

`const.expr`, revised: A *constant expression* is one of these, where each
part is a constant expression too:

- a literal, also of text or bytes;
- the name of a constant, or of a const parameter in scope;
- an operation that the compiler supplies (`const.eval.supplied`), also with
  its proof, as in `Self::BLOCK * 2 by p`;
- a tuple, array, struct, enum or union value, also `[e; n]`;
- a field of a constant expression, or an element of one that is an array;
- `if c { a } else { b }`, or a longer chain of `else if`, where every
  branch is one constant expression;
- `cfg!(..)`, as [RFC 0121](121-proposed-asm-code.md) says; an `if` whose
  test is made of `cfg!`s is selected by `cfg.helpers`, as in a body;
- where a proof is expected, a proof (`const.proof`);
- where a `Static<T>` is expected, what
  [types.static.form](52-proposed-static-data.md) allows.

Nothing else is one: no call of a function or method, no operator that a
type implements in a trait, no `match`, no loop, no `let` and no block
with statements. The initializer of a run-time constant, of a `static` and
of a `static mut` is a constant expression. So is an array length, a count
and a const argument, within the limits of `types.arg.const`. The
initializer of a logical constant is logical code instead, by RFC 0094.

r[const.eval.supplied]
The compiler supplies these operations in a constant expression:

- the arithmetic, comparison, bit, shift and conversion operators on
  integers, `bool` and `char`, with `&&`, `||` and `!`;
- `size_of<T>()` and `align_of<T>()`;
- `len()` of a text, an array or a slice, also of one that a `Static` points
  to, written `NAME.len()` or `NAME.*.len()`;
- every float operation of `ops.float.prims`
  ([chapter 60](60-proposed-floats.md)), written as an operator or as a
  method, with the exact result that chapter gives. An operation that
  gives a NaN is an error, unless it is a negation or `from_bits`, since
  the bits of that NaN are not fixed.

```
const BLOCK: usize = 4096;
const SHIFT: u32 = if BLOCK > 1024 { 12 } else { 10 };          // accept
const WIDTH: usize = NAME.len();                                // accept: 5
const TOP: u32 = max(3, 4);                                     // reject: const.expr (a call)
```

`const.eval`, revised: A constant expression has the value that its code
would have when the program runs, on the target it is compiled for. The
compiler computes it. An operation that has no result, such as an overflow,
a division by zero, a conversion out of range or an index out of bounds,
is an error, which names the operation and its values. Of an `if`, both
branches are typed and only the one taken is computed. A proof in a branch
is checked with the condition known, also in the one that is not taken.

In a constant with parameters (`const.impl`, `const.trait`) every operation
is proved instead, for all values of the parameters, each branch with its
condition known: that it has a result, and for a float operation that the
result is not a NaN.

The value of a constant expression has at most 256 MiB of bytes that the
initializer gives. The rest of an enum or a union, beside the variant that
is written, does not count. A larger value is an error. Where the size depends on
parameters, a program is not built if it uses the constant at arguments
that give a larger one.

r[const.eval.order]
No constant is defined by itself. Declarations may otherwise stand in any
order.

A constant *needs* what its type, its initializer and the proofs in it name,
also a proof that a `_` or an operator has found, and what those need in turn:

- A static needs what a constant with its type and initializer would, also where
  it is named for a handle to it.
- A logic fn and a law need what their signature and their body name. A runtime
  function needs what its signature names.
- A type needs the array lengths and const arguments written in it, and the
  types that it holds inline ([types.decl.finite](02-types.md)). A pointer
  holds nothing inline, and neither does a `Static`. A
  struct also needs the constants in the bounds of its proof fields
  (`layout.spare.read`), since the size of an enum around it depends on them.
  A bound that is too large to be read counts too.
- `size_of<T>()` and `align_of<T>()` name `T`.
- A path names what it leads to, and the array lengths and const arguments
  written in it. It does not need the types and implementations that it goes
  through, so `Page::SIZE` does not need `Page`.

This is judged with the arguments in place. The constant of a known type is the
one that its implementation gives or inherits. The constant of a type
parameter, or of an associated type of one, is unknown and needs nothing,
unless a bound says which type it is.

It is an error if a constant, a static or a declared type needs itself at the
same arguments, where logical arguments do not count. The error shows the
path. What is judged is what [gen.recursion](17-generic-declarations.md) judges,
with its limit: each declaration with its parameters unknown, and then whatever
it names, at the arguments that it gives. For this rule logic fns, laws,
contracts, types and the members of an implementation are such declarations too.

- Where a trait value is made, every constant of the implementations that it
  hides is named, and of those that they lead to through a supertrait or a bound
  on an associated type. Where a method with type parameters of its own is called
  through a trait value, the same holds for the implementations that meet the
  bounds of those parameters.
- Otherwise an implementation that only meets a bound is not named by that.
- A declaration that cannot lead to a constant, a static, a size or an array
  length, whatever its arguments are, is not followed. The limit does not apply
  to it here. A member of a type parameter can lead where that member of any
  implementation can.

**Constants in proofs.** A logical constant, and a constant or static whose type is
a proof or holds one, is a logical definition as well. An error about one says that
it depends on itself.
[logic.fn.total.group](127-proposed-types-in-groups.md) and
[core.check.trait.acyclic](99-proposed-projected-bounds.md) hold for it as for a
logic fn without parameters or a logical member, and a trait that has one
carries laws. A `Static<T>` holds a proof if `T` does. A trait is judged by the
types written in it, where a type parameter, `Self` and an associated type hold
none. So are the proofs in the initializer of a constant with
parameters (`const.impl`, `const.trait`), taken together: what names the
constant at arguments that name a parameter depends on them. An implementation is
built from them, and then a requirement by a supertrait or a `where` clause counts
whatever its trait is. Any other run-time constant is its value in a proof, and
naming it depends on nothing, since its model names no implementation apart from the proofs in it (`core.check.const.item`).

```
const A: usize = B + 1;
const B: usize = A;                                   // reject: const.eval.order (A needs B, B needs A)
struct S { b: [u8; C] }
const C: usize = size_of<S>();                        // reject: const.eval.order (C needs the size of S, which needs C)
struct Node { next: Ptr<Node>, pad: [u8; PAD] }
const PAD: usize = 64 - size_of<Ptr<Node>>();         // accept: a pointer to a Node does not need PAD
struct Page { header: [u8; Page::HEADER], body: [u8; Page::BODY] }
impl Page {
    const HEADER: usize = 16;
    const BODY: usize = 4096 - Page::HEADER;          // accept: this does not need the fields of a Page
}

struct Pad<C> { c: C }
impl<C: Cipher> Pad<C> { const SIZE: usize = C::BLOCK; }
impl Cipher for Aes {
    const BLOCK: usize = 16;
    const FRAME: usize = Pad<Aes>::SIZE;              // accept: it needs Aes::BLOCK
}
trait Int { const BITS: u32; type Unsigned: Int; }
impl Int for u32 { const BITS: u32 = 32; type Unsigned = u32; }        // accept

logic fn bad() -> @(0 != 0) { ZERO.ok }
const ZERO: NonZero = NonZero { v: 0, ok: bad() };    // reject: const.eval.order (ZERO needs `bad`, which needs ZERO)

impl<C: Cipher> Twice<C> { const PAIR: usize = C::BLOCK * 2 by fits<C>(); }
logic fn fits<C: Cipher>() -> @(C::BLOCK * 2 < pow2(usize::BITS)) {
    let h: @(Twice<C>::PAIR < pow2(usize::BITS)) = _;
    h                                                 // reject: const.eval.order (PAIR is a `usize` only because of `fits`)
}
```

r[const.target]
`MIN` and `MAX` of `usize` and `isize` have the values of the target that
the program is compiled for. `std` writes them as constant expressions,
such as `!0usize`.

r[ops.float.exact]
On `f32` and `f64`, the operators `+`, `-`, `*` and `/` give the result
IEEE 754 defines for binary32 and binary64, rounded to nearest with ties
to even, whenever that result is not a NaN. Subnormal results are kept, an
operation is never carried out at a wider precision, and a multiplication
and an addition written as `a * b + c` are never fused. Negation changes
the sign bit and nothing else. A comparison is the one IEEE 754 defines.
This holds when the program runs, on every target and backend, and when
the compiler computes a constant.

## What a use means

`const.use`, revised: A run-time constant is used in four ways.

- In runtime code it is a value. `&K` borrows it, and `&mut K` borrows a
  copy of it, as both do for a literal.
- In logical code, contracts among it, it is its model. Its value is
  known, as if the value were written in its place. Outside the module of a
  type with private fields, such a value is known as a whole, and its
  private fields cannot be read.
- As an array length, a count or a const argument it is its value.
- As a pattern it matches its value ([ops.pat.const](31-proposed-patterns-and-matching.md)).

An error that says what could not be proved writes the constant's name,
and gives its value if it is a number, a `bool` or a `char`.

```
const LIMIT: u32 = 100;
fn set(x: u32) needs(@(x < LIMIT)) {}
fn f() { set(99) }                                    // accept
fn g() { set(100) }                                   // reject: the `needs` of set
```

r[const.compile]
The value of a constant is kept in the read-only data of the program, and
not repeated at each use. A use that reads a field or an element, borrows
the constant with `&`, or calls a method that takes `&self` reads it there
and copies nothing else. A constant whose value is one number, `bool` or
`char` is written in the code instead where the constant is used by value.
Nothing is said of the address: two
borrows of a constant may give one address or two. A constant that only the
running program knows (`types.arg.const.hidden`) is copied or computed at each
use.

`static.align` of RFC 0128 is revised to match, by which only a constant that
is placed through a `Static<T>` counts: A program is not built if it reads a
constant in place, by a borrow, a handle or a member table, whose type is
aligned to more than a target guarantees for a static. Code can copy such a constant to a
variable and borrow that.

r[const.proof]
`types.class.literal`, revised in one point: a proof type `@P` is
`Literal`, and a struct, enum or union that declares `Literal` may have a
field of such a type. So a constant may be a proof or hold one. The proof
is written in the initializer, and `_` is one. It is checked where the
constant is declared. A type that holds a proof is not the type of a const
parameter.

```
const HEADER_IS_16: @(size_of<Header>() == 16) = _;   // accept if it is, an error if not

#[derive(Literal)]
struct NonZero { v: u32, ok: @(v != 0) }
const ONE: NonZero = NonZero { v: 1, ok: _ };         // accept
const ZERO: NonZero = NonZero { v: 0, ok: _ };        // reject: `0 != 0` is not proved
```

## Text

A text constant is a handle, `const NAME: Static<str> = "north";`, by the rules
of [chapter 52](52-proposed-static-data.md). It is a value like any other: it is
copied, stored in a field and used as a pattern. The same holds for a table
whose type does not say its length, `const PRIMES: Static<[u32]> = [2, 3, 5, 7];`.

`types.static.form`, revised in two points: A handle is also formed where a
const argument of type `Static<T>` is expected. And the name of a constant
forms one also if it mentions a type parameter or a const parameter, as
`S::TABLE` does: the handle is to that constant's value for the arguments
of the use. Any other expression that mentions such a parameter still forms
none. For a type that only the running program knows, see
`types.arg.const.hidden`.

```
const NAME: Static<str> = "north";
struct Command { name: Static<str>, args: u32 }
fn greet(who: &str) {}
fn f(s: &str) -> bool { greet(&NAME.*); greet("north"); s == NAME.* }   // accept
const GO: Command = Command { name: NAME, args: 1 };  // accept
const SOUTH: str = "south";                           // reject: const.item (`str` has no fixed size)
const EAST: &str = "east";                            // reject: const.item (`&` is a mode)
```

A handle is not the text. As with a `Box` or a `Ref`, `NAME.*` is the place it
leads to ([ops.deref](148-proposed-deref.md)). An argument is written `&NAME.*`
and an operand `NAME.*`, and `NAME.len()` needs no `.*`. A function that returns `&str` gives `NAME.get()`
([types.static.read](52-proposed-static-data.md)), which does not borrow the
handle. Two handles are compared by the texts they lead to.

`text.lit.bare`, revised: A text literal may be written with no `&` where a
`&str` argument is expected, as an operand of a comparison whose other operand
is a `str`, and as the result of a function that returns `&str`. The same
holds for a byte literal and `&[u8]`. It holds for the literal alone, and not for the
name of a constant.

```
fn run(c: Command) -> bool { greet(&c.name.*); c.name == NAME }      // accept
fn name(c: Command) -> &str { c.name.get() }          // accept
fn east() -> &str { "east" }                          // accept
fn g(c: Command) { greet(c.name) }                    // reject: values.modes.call-site
```

`ops.pat.const`, revised in one sentence: A constant pattern's type is an
integer type, `char`, `bool` or, for a `&str` scrutinee,
`Static<str>`. A
text pattern, a literal or a constant, matches a text with the same bytes,
and its arm knows that the two are equal. The name is written without
`*`, since a pattern has no such form. A constant that names a generic
parameter, as `C::NAME` does or `Self::HALF` in a generic `impl`, is not a
constant pattern, since its value is not known.

## Const parameters

`types.param.const`, revised: A const parameter is declared `const N: T`
in the generic parameters of a function, method, struct, enum, union,
trait, implementation, logic fn or type alias. `T` is `Literal` and
`Structural`, holds no proof, and names no generic parameter. A logical
parameter `n: T` may be declared in the same places, a trait among them
with a parameter of any logical type (`gen.trait.logical` is revised, which
allows only an opaque one).

r[types.param.const.value]
In its declaration a const parameter is a value of its type, the same at
every use of its name. In runtime code the name gives a copy of the value.
It is not a place. In logical code it is the value's model.

```
struct Ring<const N: usize> { buf: [u8; N], head: usize }
trait Hash<const BITS: u32> { fn hash(&self) -> u64; }
type Page<const N: usize> = [u8; N];
struct Flag<const ON: bool, const C: char> {}         // accept
struct Named<const NAME: Static<str>> {}              // accept
struct Scale<const F: f32> {}                         // reject: types.param.const (not `Structural`)
fn capacity<const N: usize>(r: &Ring<N>) -> (c: usize) gives(@(c === N)) { N }    // accept
```

r[types.arg.const]
The argument for a const parameter is one of these, of the parameter's
type:

- a const parameter in scope, alone;
- a constant that names a generic parameter, alone: `C::BLOCK`,
  `Self::HALF`;
- a constant expression that names no generic parameter.

So no expression in a type computes with a generic parameter. A relation
between sizes is stated in a `needs`. In a signature none of them has a `cfg!`
in it ([cfg.placement](19-configuration-and-tests.md)), also not inside an `if`. A
signature may name a constant whose value depends on the configuration. In a list of generic arguments, a
constant expression is a literal, a negated number, the path of a constant
or an expression in braces. An array length and a count are const
arguments of type `usize`, and may be any expression without braces.

```
const LIMIT: usize = 8;
fn id<const N: usize>(a: [u8; N]) -> [u8; N] { a }
fn uses<const N: usize>(a: [u8; N], b: [u8; LIMIT * 2], r: Ring<LIMIT>) {
    let p = id<N>(a);                                 // accept
    let q = id<{ LIMIT * 2 }>(b);                     // accept
}
fn grow<const N: usize>(a: [u8; N]) -> [u8; N + 1] {} // reject: types.arg.const
```

r[types.arg.const.hidden]
In an instance ([gen.recursion](17-generic-declarations.md)) a type is
*hidden* if only the running program knows it: a type introduced by taking a
trait value apart, or a type parameter of a method in a trait value's member
table. A constant whose path mentions a hidden type is then known only when
the program runs. An instance can use its value, which it reads from a member
table or computes, and can borrow that value.

A program is not built if it has an instance that uses such a constant where the
compiler must know it: as an array length, as a const argument, or for a handle to
it (`types.static.form`). This is judged
with the instance's arguments in place, for everything that the instance
names: each type, with aliases, associated types and the fields of declared
types written out, also behind a pointer; each function, method and trait with
its arguments; and the type and the value of each constant. Contracts, proofs
and logical arguments are erased and do not count.

One body in a member table stands for all type arguments of a method. So a method
has no entry in any member table if it has a const parameter of its own, or if its
body would break this rule in an implementation that the program puts in one. A
program is not built if it has an instance that calls such a method on a hidden
type.

`gen.any.layout` is revised to match: with the body of a trait value type
written out in the same way, no array length and no const argument in it is a
constant whose path mentions a bound type name. The size of the type would
depend on it, or no code could use what it points to.

```
type AnyCipher = Any<|C: Cipher| -> Box<C, Malloc>>;
type WithBlock = Any<|C: Cipher| -> (Box<C, Malloc>, [u8; C::BLOCK])>;         // reject: gen.any.layout
struct Frame<C: Cipher> { b: [u8; C::BLOCK] }
type WithFrame = Any<|C: Cipher| -> Box<Frame<C>, Malloc>>;                    // reject: gen.any.layout

fn zeros<C: Cipher>(c: &C) -> usize { let a = [0u8; C::BLOCK]; a.len() }
fn block<C: Cipher>(c: &C) -> usize { C::BLOCK }
fn f(d: &AnyCipher) -> usize { let AnyCipher(c) = d; block(&c.*) }      // accept
fn g(d: &AnyCipher) -> usize { let AnyCipher(c) = d; zeros(&c.*) }      // reject: types.arg.const.hidden
```

r[types.arg.const.same]
Two const arguments without generic parameters are the same when their
values are equal, which for text compares the bytes. A const parameter is
the same only as itself. A constant that names a generic parameter is the
same only as the same constant with the same arguments, until the
arguments are known and it has a value. What a proof knows makes no two
arguments the same.

```
const FOUR: usize = 2 + 2;
fn a(x: [u8; 4]) -> [u8; FOUR] { x }                  // accept
fn b<const N: usize>(x: [u8; N]) -> [u8; 4] needs(@(N == 4)) { x }     // reject: types.arg.const.same

fn pad<C: Cipher>(b: [u8; C::BLOCK]) -> [u8; C::BLOCK] { b }           // accept
fn aes(b: [u8; 16]) -> [u8; 16] { pad<Aes>(b) }                        // accept: Aes::BLOCK is 16
fn mix<C: Cipher>(b: [u8; C::BLOCK]) -> [u8; 16] { b }                 // reject: types.arg.const.same
```

r[types.arg.const.infer]
A const argument that a use leaves out is found as a type argument is: from
the types of the arguments and from the type expected of the result. A
proposition finds none. If nothing does, it is an error.

```
fn concat<const N: usize, const M: usize, const K: usize>(a: &[u8; N], b: &[u8; M]) -> [u8; K]
    needs(@(K == N + M)) { .. }
let c: [u8; 7] = concat(&a, &b);                      // accept: K is 7
let d = concat(&a, &b);                               // reject: types.arg.const.infer
```

`types.array`, revised in one sentence: in `[T; N]`, `N` is a const
argument of type `usize` (`types.arg.const`). A type that is too large for
the target is refused by [mach.value.size](82-proposed-machine-model.md).

r[gen.const.once]
A declaration with a const parameter is checked once, with the parameter
standing for any value of its type. A use checks the `needs` and the
bounds with the argument in the parameter's place, and no body again. A
branch on a const parameter is an ordinary branch.

```
fn first<const N: usize>(a: &[u32; N]) -> u32 { a[0] }                    // reject: gen.const.once
fn head<const N: usize>(a: &[u32; N]) -> u32 needs(@(N > 0)) { a[0] }     // accept
```

r[gen.compile.const]
A function is compiled once for each value of the const parameters that it
may use, in every kind of build. In the compiled function the parameter is
that value. A function is also compiled once for each type given for a type
parameter `C`, if it, or an instance that it needs, uses a constant whose path
mentions `C` for anything that `types.arg.const.hidden` does not allow for a
hidden type, or calls on `C` a method that has no entry in a member table. The
compiler may use one compiled function for several values or
types if a program cannot tell.

This revises `gen.compile` and `elab.dictionary`
([chapter 17](17-generic-declarations.md)), by which a development build
compiles a generic function once, and adds these parameters to those that
`gen.any.compile` compiles once for each argument. A dictionary has no entry for
a constant that needs itself: nothing in the program reads it (`const.eval.order`).

`gen.recursion`, revised for const arguments: A const argument, or an array
length, may be the constant of a generic parameter, though it may still not be
computed from one in any other way. The value that such a constant gives is a
part of the type or instance that it is written in. It nests as deep as the
deepest type in the constant's path, or one deeper than the deepest value there
if that is more. So `Step<S::NEXT>` with `Step<0>` for `S` nests one deeper than
`Step<0>`. Any other value is no part, and nests 0 deep.

Types and instances are told apart by their names and values, not by how deep
they nest. One that is reached in several ways nests as deep as the least deep
of them, and is followed once. A constant without a known value, since its path
mentions an unknown type or value, is one unknown value, the same for all such
constants. In a declared type such a constant counts as larger than the types
and const arguments in its path, as an associated type does.

At each depth there are finitely many types and values, so the limit of 128 still
ends every chain.

```
trait Next { const NEXT: usize; }
struct Step<const N: usize> {}
impl<const N: usize> Next for Step<N> { const NEXT: usize = if N < 1000000 { N + 1 } else { 0 }; }
fn up<S: Next>(more: bool) -> u32 { if more { up<Step<S::NEXT>>(more) } else { 0 } }
fn main() -> u32 { up<Step<0>>(false) }               // reject: gen.recursion

impl<const N: usize> Ring<N> {
    const HALF: usize = N / 2;
    fn levels() -> usize { if N > 1 { Ring<Self::HALF>::levels() } else { 0 } }      // accept: 64, 32, .. 1, 0, 0
}
struct Chain<const N: usize> { next: Ptr<Chain<Step<N>::NEXT>> }       // reject: gen.recursion
```

r[gen.impl.const]
In the head of an `impl`, every const argument is a const parameter of the
`impl`, and each is written there once. So a value never chooses an
implementation or a member. `gen.impl.coherence` is revised to match: it
ignores const arguments, as it ignores logical ones.

```
impl<const N: usize> Name for [u8; N] { .. }          // accept
impl Name for [u16; 4] { .. }                         // reject: gen.impl.const
impl Tag<1> { fn one(&self) {} }                      // reject: gen.impl.const
fn one(t: &Tag<1>) {}                                 // accept: a function may be for one value
```

## The core

r[core.syntax.const.item]
A constant is not a declaration of its own in the core
([RFC 0210](../design/rfcs/0210-constants-in-the-core.md)). One without
parameters is a function without parameters that gives its value, and a use is
that value: a scalar, a text, a tuple, an array, a repeated value, a struct, an
enum or union variant, or a handle to static data. One with parameters is an open logic
fn that is its value, its *model*, and a function that gives a value with that
snapshot. A logical constant, or one that is a proof, is only a logic fn.
A run-time constant whose value holds a proof has the function, and a use calls it in logical code too. A constant of
a trait is such a pair of members, and an implementation gives both. Where it takes a default,
its function calls the default's.

```
open logic fn c.model<a..>() -> Snap<T> { t }
fn c<a..>() -> (r: T) gives(@(snap!(r) === c.model<a..>())) { t }
```

r[core.check.const.item]
The core checks these as it checks any logic fn, function and implementation,
where the constant is declared. It takes nothing from the compiler's
arithmetic: a value that stands at a use is checked there, as a literal is. Where
an initializer names a constant of a known implementation, the model has the body
of that constant's model in its place, with the arguments put in
(`const.eval.order` makes this end). A constant of an abstract implementation is an opaque term of
type `Snap<T>`. Models are admitted in one order with the logic fns.

`core.check.trait.acyclic` ([chapter 99](99-proposed-projected-bounds.md)), revised in one point: The model of
a run-time constant counts as a logical member of its trait where that trait is required as a supertrait or
in a `where` clause, and not where it is the bound of an associated type. So no implementation is built from itself through a
supertrait with constants. The proofs in a model count everywhere. For `core.check.impl.founded.limit` a model
is not a logical member. The core refuses a model whose path to a constant has an associated type in it,
as `const.impl.projected` says.

r[core.syntax.const.arg]
A const parameter in the core has a type `T`. `T` has a fixed size, names no generic parameter, is plain
([core.ctx.drop](13-core.md)), and contains no proof, logical field, `Ptr` or function pointer. What a handle in `T` leads to
meets the same conditions, except that it may be a text or a slice. `T` doesn't lead to the declaration that has the parameter, in any number of steps. A type leads to
the declarations that it names, and a declaration leads to those that its fields, also behind handles, its
const parameters' types, its bounds and its associated types name. The argument is one of:

- a closed value of type `T`: a scalar, a text, a handle to static data, or a tuple, array, repeated value, struct,
  or enum or union variant of such values;
- a const parameter in scope of type `T`;
- a constant of type `T` that names a generic parameter, at its arguments ([RFC 0213](../design/rfcs/0213-lengths-from-constants.md)).

A handle in a value holds its content and names no static. That a value was built where the private fields of its structs may be
set is checked by the type checker, not by the core.

In [core.syntax.types](13-core.md), `n` in `[T; n]` is a const argument of type `usize`, and a struct, enum or union
takes const arguments beside its types and logical indices. In [core.syntax.places](13-core.md), a const parameter is an operand,
as a constant is. The term of a value is its snapshot, the term of a parameter is a variable of type `Snap<T>`,
and the term of a constant is its model at its arguments.

r[core.check.const.arg]
Two const arguments are the same when they are equal as values: an integer, `bool` or `char` by value, a float by its
bits, a text by its bytes, a handle by its content, any other value part by part, a parameter only as itself, and a constant as the same constant at the same arguments, whichever
bound or implementation gives it.
An array or slice whose elements are all the same is the same as the repeated value with the same element and the same count, and two of no
elements are the same. Comparing them never writes a repeated value out. No proof makes two arguments the same.

`core.check.static-addr`, revised in one point: a const parameter or a const argument of type `static T`, or a part of one, is also
an operand of that type. Its address is that of a static with this content, and which one is not specified.

`core.dyn.static`, revised in one point: at the start of a run the heap also holds a block for the content of each handle in a const
argument that the program uses. Handles with the same content may share one.

`types.param.const`, revised in one more point: the type of a const parameter doesn't lead to the declaration
that has the parameter, directly or through other declarations (`core.syntax.const.arg`).

```
enum Kind { Leaf, Node(Static<Tag<{ Kind::Leaf }>>) }
struct Tag<const K: Kind> {}                          // reject: `Kind` needs `Tag`
```

r[core.check.const.value]
A constant as a const argument, or in a bound of `core.check.spare`, counts as its value once its arguments name no type parameter and no const parameter. The
core gets the values in a table, from a constant and its arguments to the value. For each entry the
kernel checks by computation that the constant's model at these arguments is the value, where a constant that this
needs is read from the table too, and a size is worked out from its type by [mach.value.size](82-proposed-machine-model.md). So the arithmetic that found the value is not trusted. This happens after
`core.check.const.order` has accepted the program, so it
ends. Nothing that a program proves counts until its walk and every entry have passed. A constant that is not in the table is the same only as itself, and an instance that needs its value is refused, as for a hidden
type (`types.arg.const.hidden`).

r[core.check.const.order]
The core judges `const.eval.order` itself, on every declaration that a program or its libraries have, if one of them has a constant as a const argument
or in a bound of `core.check.spare`. A struct needs the constants that stand by name in its
conditions, and for a field whose type is a parameter those in the list for the argument given. One without
parameters is not among them, since the core has its value: `core.check.const.item` checks it.
What a declaration names, what it needs, where the walk starts, which arguments count and which declarations are not followed is as that rule says. In particular, the walk follows
what stands behind a pointer, but a pointer needs nothing. These points are added:

- The proofs in a declaration are those that the core checks, so a proof that a search has found is among them.
- A constant as a const argument is named and needed, also where its value is known. Instances are told apart by its value in the table, as
  [gen.recursion](17-generic-declarations.md) says.
- An unknown type is known by every equality that the core's comparison of types uses there.
- `const.eval.order` is revised in one point: where a trait value is made, the associated types that its member tables and type records lead to are
  named as well. So are those of the types given to a method's own type parameters where it is called through a trait value.

```
trait Int { const LEN: usize; type Unsigned: Int; }
struct Buf<D: Int> { b: [u8; D::Unsigned::LEN] }
struct Pad<C> { c: C }
impl<C> Int for Pad<C> { const LEN: usize = if size_of<C>() == 0 { 1 } else { 0 }; type Unsigned = Pad<C>; }
struct J {}
impl Int for J { const LEN: usize = 1; type Unsigned = Pad<u32>; }             // accept: Buf<J> needs Pad<u32>::LEN and the size of u32

struct K {}
impl Int for K { const LEN: usize = 1; type Unsigned = Pad<Buf<K>>; }          // reject: Buf<K> needs Pad<Buf<K>>::LEN, which needs the size of Buf<K>

struct Block<C: Int> { next: Ptr<Block<C>>, b: [u8; C::LEN] }                  // accept: behind the pointer it needs nothing
```

### What a law may name

`core.check.trait`, revised in one point (RFC 0220): a trait's interface is a family over more than the model
types named there. The trait lists the types whose snapshots or models its laws name, each `Self`, a type parameter of the
trait, or an associated type without parameters of its own. The interface takes, in this order: the model types; the snapshot
type and the model function of each listed type; each const parameter of the trait, as its value and for a `usize` the
fact that it fits; and the dictionaries of the supertraits.

In a bound the interface is applied to the logical variables that the bound's receiver, its arguments and its associated types
bring into scope. For an associated type that the bound binds (`N = U`), and for an argument that is no variable, it is applied to
that type's own snapshot type, model type and model function. A bound on `ModelOf<T>` takes that model type as the snapshot type and the
identity as the model function. In an implementation the interface is applied to what the types themselves have, and to the
values of the const arguments. A const argument that is a parameter or a constant of a generic parameter gives its own term.

Making and opening a trait value do the same at the hidden types. The arguments of an opened type's bound are read in the scope
where the trait value is opened. So a witness is checked for the model function that its type has, and no other.

```
trait Faithful {
    logic fn same(a: Snap<Self>, b: Snap<Self>, h: @(<Self as Model>::model(a) === <Self as Model>::model(b))) -> @(a === b);
}
struct Tag { id: u32, note: u32 }                     // its model is written by hand, and is `id` alone
impl Faithful for bool { .. }                         // accept
impl Faithful for Tag { .. }                          // reject: two tags with one `id` can differ

trait Window<const N: usize> {
    logic fn start(i: Nat) -> Nat;
    logic fn inside(i: Nat, h: @(i < N)) -> @(Self::start(i) < N);    // accept
}
```
