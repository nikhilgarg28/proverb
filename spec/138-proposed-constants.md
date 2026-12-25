# 138. Proposed: constants (RFC 0138)

**Every rule in this chapter is proposed by
[RFC 0138](../design/rfcs/0138-constants.md). None is accepted.** Rules marked "revised" replace their namesakes in chapters 2,
3, 7, 15, 17, 23, 31 and 52 if the RFC is accepted. Until then those
chapters keep their text.

A *constant* here is what a `const` declares. It is a *run-time constant*
if its type is a run-time type and a *logical constant* if its type is
logical. The rules for logical constants are `const.logical`,
`const.logical.expr` and `const.logical.index` of RFC 0094. This chapter
only says that they hold in every place where a constant may be declared.

## Where a constant may be declared

`const.item`, revised: `const NAME: T = e;` declares a constant. `T` is
logical, or it is `Literal`
([types.class.literal](52-proposed-static-data.md)). It may be `str` or
`[U]` (`const.unsized`). A constant may be declared in a module, in the
block of a body (`const.local`), in an `impl` (`const.impl`) and in a trait
(`const.trait`). What it means does not depend on the place, except for
which names `e` and `T` may use.

```
pub const BLOCK: usize = 4096;
const NAME: str = "north";
const PRIMES: [u32] = [2, 3, 5, 7];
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
- `len()` of a text, an array or a slice;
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
No constant is defined by itself. Constants and statics stand in one order
with the logic fns, by the rules that hold for those
([logic.fn.total](05-logic.md),
[logic.fn.total.group](127-proposed-types-in-groups.md),
[core.check.generic-logic](17-generic-declarations.md)). For them a
constant, or a `static`, is a logic fn without parameters, whose body is its
value. A constant of a trait or an implementation is a logical member of it.
So a trait with a constant carries laws in the sense of
`core.check.trait.acyclic` ([chapter 99](99-proposed-projected-bounds.md)).

A declaration *uses* all that its checked form names, in its type and in its
value, whether the source writes it or not:

- constants, statics, logic fns, propositions and types, and the lengths and
  const arguments in those types;
- the evidence for every bound, with all that this evidence carries: the
  logical members and constants of the implementation, the evidence for its
  supertraits, and that for the bounds on its associated types;
- the operators that a type implements, and whatever a `_` has found.

It does not use the body of a runtime function. `Aes::BLOCK` uses that
constant of the implementation, and not its other members. A member that an
implementation inherits is a member of that implementation, in which `Self`
is the implementing type.

A constant that uses itself in this way, through any number of others and
with whatever arguments, is an error, which shows the path. No measure helps
it, since it has no parameter that could get smaller. Declarations may
otherwise stand in any order.

So a constant of `impl Cipher for Aes` cannot use a type or a logic fn that
asks for `Aes: Cipher`. It can stand outside the implementation. A default
that gives `Self` to a bound by the trait itself would fail in every
implementation that inherits it, so it is an error in the trait.

```
const A: usize = B + 1;
const B: usize = A;                                   // reject: const.eval.order (A needs B, B needs A)
struct S { b: [u8; C] }
const C: usize = size_of<S>();                        // reject: const.eval.order (C needs the size of S, which needs C)

logic fn bad() -> @(0 != 0) { ZERO.ok }
const ZERO: NonZero = NonZero { v: 0, ok: bad() };    // reject: const.eval.order (ZERO needs `bad`, which needs ZERO)

trait Claim { const HOLDS: @(0 == 1); }
trait Sub: Claim {}
impl Sub for Unit {}
logic fn take<T: Sub>() -> @(0 == 1) { T::HOLDS }
impl Claim for Unit { const HOLDS: @(0 == 1) = take<Unit>(); }          // reject: const.eval.order (`Unit: Sub` carries `Unit: Claim`)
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
  copy of it, as both do for a literal. A constant of an unsized type is a
  place instead (`const.unsized`).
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
`char` is written in the code instead. Nothing is said of the address: two
borrows of a constant may give one address or two.

`static.align` of RFC 0128 is revised to match, by which only a constant that
is placed through a `Static<T>` counts: A program is not built if it reads a
constant in place, by a borrow or a handle, whose type is aligned to more
than a target guarantees for a static. Code can copy such a constant to a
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

## Text and slices

r[const.unsized]
A constant of type `str` or `[U]` is a name for its text or its elements,
as a text literal is one without a name
([text.lit.str](15-text.md)). The initializer of a `str` is a text literal,
and that of a `[U]` is a constant expression of a type `[U; N]`. Either may
also be the name of a constant of the same unsized type. The constant is used where a place of its
type can be: it is borrowed with `&`, or without the mark wherever a literal
may be (`text.lit.bare`), it is the receiver of a method, an operand of a
comparison or a pattern, and its elements are read. Its value
is not copied, so it cannot be moved to a variable, a field or a by-value
parameter, and `&mut` of it is an error. Where a `Static<str>` or a
`Static<[U]>` is expected, its name
forms one (`types.static.form`). Its length is known, except for a constant
of a type parameter.

`types.static.form`, revised in two points: A handle is also formed where a
const argument of type `Static<T>` is expected. And the name of a constant
forms one also if it mentions a type parameter or a const parameter, as
`S::LABEL` does: the handle is to that constant's value for the arguments
of the use. Any other expression that mentions such a parameter still forms
none. For a type that only the running program knows, see
`types.arg.const.hidden`.

```
const NAME: str = "north";
struct Command { name: Static<str>, args: u32 }
fn greet(who: &str) {}
fn f(s: &str) -> bool { greet(NAME); greet(&NAME); s == NAME }     // accept
const GO: Command = Command { name: NAME, args: 1 };  // accept: a handle to the same text
fn g() { let n = NAME; }                              // reject: const.unsized (a `str` cannot be moved)
```

r[types.static.lend]
A value of type `Static<T>` may be written, without a mark, where a `&T` is
expected (`values.modes.call-site` gains this exception): for a
parameter `&T`, as an operand of a comparison whose other operand is a `T`,
and as the result of a function that returns `&T`. It lends the place that `get`
([types.static.read](52-proposed-static-data.md)) yields. The rule applies
only when `T` is known before the expression is looked at.

`text.lit.bare`, revised: A text or byte literal may be written in the same
places, for `&str` and `&[u8]`. So may the name of a constant of type `str`
or `[U]`, for `&str` and `&[U]`.

```
fn run(c: Command) -> bool { greet(c.name); c.name == NAME }     // accept
fn name(c: Command) -> &str { c.name }                // accept
fn g<T>(x: &T) {}
fn h(c: Command) { g(c.name) }                        // reject: `T` is not known
```

`ops.pat.const`, revised in one sentence: A constant pattern's type is an
integer type, `char`, `bool`, `str` or, for a `&str` scrutinee,
`Static<str>`. A
text pattern, a literal or a constant, matches a text with the same bytes,
and its arm knows that the two are equal. A constant that names a generic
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
between sizes is stated in a `needs`. In a list of generic arguments, a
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
table. Code can use the value of a constant of a hidden type, which it reads
from the table. What the compiler has to know cannot depend on it:

- A program is not built if it has an instance that uses a type in which a
  constant that mentions a hidden type is an array length or a const
  argument. A type is used by a value, a parameter or a result of it, and as
  a type argument, that of `size_of` among them. This is judged with the
  instance's arguments in place, and with aliases, associated types and the
  fields of declared types written out, also behind a pointer.
- A program is not built if it has an instance that forms a handle to, or
  returns a borrow of, a constant of a type that is made of a hidden type,
  such as `Wrap<S>::ROW`. No compiled program holds that value. A constant of
  the hidden type itself is in its table.
- A method with a const parameter of its own cannot be called through a
  trait value, and has no entry in a member table.

`gen.any.layout` is revised to match: with the body of a trait value type
written out in the same way, no array length and no const argument in it is a
constant that mentions a bound type name. The size of the type would depend
on it.

```
type AnyCipher = Any<|C: Cipher| -> Box<C>>;
type WithBlock = Any<|C: Cipher| -> (Box<C>, [u8; C::BLOCK])>;         // reject: gen.any.layout
struct Frame<C: Cipher> { b: [u8; C::BLOCK] }
type WithFrame = Any<|C: Cipher| -> (Box<C>, Frame<C>)>;               // reject: gen.any.layout

fn zeros<C: Cipher>(c: &C) -> usize { let a = [0u8; C::BLOCK]; a.len() }
fn block<C: Cipher>(c: &C) -> usize { C::BLOCK }
fn f(d: &AnyCipher) -> usize { let AnyCipher(c) = d; block(c) }        // accept
fn g(d: &AnyCipher) -> usize { let AnyCipher(c) = d; zeros(c) }        // reject: types.arg.const.hidden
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
parameter `C`, if a constant that mentions `C` is an array length or a const
argument in a type that the function uses (`types.arg.const.hidden`), or in
an instance that it needs. The compiler may use one compiled function for
several values or types if a program cannot tell.

This revises `gen.compile` and `elab.dictionary`
([chapter 17](17-generic-declarations.md)), by which a development build
compiles a generic function once, and adds these parameters to those that
`gen.any.compile` compiles once for each argument.

`gen.recursion`, revised for numbers: A number nests as a type does. One that
is the value of a constant of a generic parameter nests one deeper than the
deepest type or number in the constant's path. Any other number nests 1
deep. A number that a program gets in several ways nests as deep as in the
shallowest of them, wherever in the program that is. A type nests one deeper
than its deepest part, its const arguments and lengths among the parts. The
limit of 128 holds for numbers and types. A constant of an unknown type or of
an unknown number, unless it has a known value, is an unknown number, and all
unknown numbers count as the same one, which nests 1 deep. In a declared
type, a constant of a generic parameter counts as larger than what its path
names, as an associated type does.

So only finitely many instances stay within the limit: each depth adds
finitely many types and numbers to those before it.

```
trait Next { const NEXT: usize; }
struct Step<const N: usize> {}
impl<const N: usize> Next for Step<N> { const NEXT: usize = if N < 1000000 { N + 1 } else { 0 }; }
fn up<S: Next>(more: bool) -> u32 { if more { up<Step<S::NEXT>>(more) } else { 0 } }
fn main() -> u32 { up<Step<0>>(false) }               // reject: gen.recursion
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
A constant is a declaration of the core, with its parameters, its type and
its value. The value is a constant term: a scalar, a text, a tuple, an
array, a repeated value, a struct, an enum or union variant, a handle to
static data, or a proof. In a constant with parameters it is any term over
them. A trait has the constants among its members, and an implementation
gives a constant for each. A text or a slice is written as itself, and a
constant that holds one is a place, as a static is.

```
const c<a..; n: T..>: T = t                   a constant declaration
o ::= ..
    | c<T..; k..>                             the value of a constant at given arguments
```

r[core.check.const.item]
A constant declaration is well formed when `t` has type `T`, and `T` is
`Literal`, in the context of the parameters. The operand `c<..>`
has type `T` and content `t` with the arguments in the parameters' place.
The logic sees through it like a definition and need not unfold it. A
constant of an abstract implementation is an opaque term of type `Snap T`.
Constants, statics, logic functions, implementations and types are admitted
in one order. `t` and `T` name only what is admitted before. An
implementation is admitted after its logical members, its constants and the
evidence that it carries: for its supertraits and for the bounds on its
associated types. Before that, no term uses it as evidence, but a term may
name one of its members that is admitted (`const.eval.order`).
