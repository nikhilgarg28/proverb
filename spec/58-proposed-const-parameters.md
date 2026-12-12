# 58. Proposed: const parameters and constant evaluation (RFC 0058)

**Every rule in this chapter is proposed by
[RFC 0058](../design/rfcs/0058-const-parameters.md), which is proposed. None is
accepted and none is implemented.** If the RFC is accepted, the `const.`
rules replace and follow `const.expr`, `const.eval` and `const.use` in
chapter 3, the `types.` rules replace and follow `types.param.const` and
`types.array` in chapter 2, the `gen.` rules join chapters 7 and 17, the
`mod.` rules replace their namesakes in chapter 16, and the `core.` rules
join chapter 13, and `ops.float.exact` joins chapter 6. It also adds one
position to RFC 0052's `types.static.form` (`types.arg.const`) and a
rule for the specs of RFC 0051 (`const.eval.spec`).

The chapter uses `Literal`, `Structural` and `Static<T>` from RFC 0052,
the root permission `Abort` from RFC 0003, and the grammar of RFC 0028.
It changes no grammar.

## Constant expressions

`const.expr`, revised: A constant expression is an expression whose
value the compiler computes. The initializer of a `const`, of a `static`
or of a `static mut` is one. So is the length of an array type, the count
of an array value, and a const argument, unless the argument is a const
parameter (`types.arg.const`). A constant expression is any expression of
the language. It is checked as the body of a function that has no
parameters, returns the type its position requires, and has
`needs(&Abort)` and no other `needs`. It depends on nothing that differs
between uses of a declaration it is written in: neither the expression
nor any code it reaches (`const.eval.code`) names a local variable or a
parameter of such a declaration, or a generic parameter of one, whether
by the parameter's name or through `Self`.

The type its position requires is `Literal`, with one exception. The
initializer of a `static mut` whose type is not `Literal` is a literal
form, and is checked as written and not evaluated. A literal form is an
array, tuple, struct or enum literal, or the name of an enum variant,
each part of which is a literal form, a proof, or a constant expression
of a `Literal` type.

So a constant expression may contain blocks, branches, loops, local
variables and calls, and each proof obligation in it is met where it is
written, as in any body. The `Abort` it holds is the compiler's to give:
a constant expression is not a root of the program, and an abort in one
is an error and not an event of the program (`const.eval`). The types
are the ones the positions have today: `const.item` for a constant,
`static.class` as RFC 0052 revises it for a static and a `static mut`,
`usize` for a length or a count, and the parameter's type for a const
argument. Only a `static mut` may have a type that is not `Literal`, and
a value of such a type can hold a proof, which the bits of an evaluated
value could not show; so it is written out. A constant expression names
a `static` only to form a `Static<T>`, as RFC 0052 says, and never names
a `static mut`.

RFC 0052's `types.static.form` forms a handle from "a constant
expression of type `T`" wherever a `Static<T>` is expected, in runtime
code too. Those words keep the meaning they had when that rule was
written: an expression built from literals, the names of constants, the
operators on integers and `bool`, `size_of`, `align_of`, and array,
tuple, struct and enum literals of such expressions. An expression with
a call or with control flow forms no handle where it stands; its value
gets one through a named constant or static.

```
fn double(n: u32) -> (r: u32) needs(@(n < 1000)) gives(@(r === n * 2)) { n * 2 }

const BLOCK: usize = 4096;
const MASK: usize = BLOCK - 1;
const D: u32 = double(21);                                       // accept: a call
const P: u32 = { let mut x = 1u32; while x < 100 { x = x.wrapping_mul(2); } x };   // accept: a loop
static TABLE: [u32; 4] = squares();                              // accept
fn f(n: usize) { let a = [0u8; n]; }                             // reject: const.expr (a parameter)
fn g<T>() { let a = [0u8; size_of<T>()]; }                       // reject: const.expr (a generic parameter)
fn h<const N: usize>(a: [u8; N + 1]) {}                          // reject: const.expr (a const parameter)
impl<T> Wrap<T> {
    fn four() -> usize { const F: usize = 2 + 2; F }             // accept: F is the same for every T
    fn size() -> usize { const S: usize = size_of<Self>(); S }   // reject: const.expr (`Self` mentions T)
}
fn none() -> Option<Ptr<u8>> { None }
static mut HEAD: Option<Ptr<u8>> = None;                         // accept: a literal form
static mut TAIL: Option<Ptr<u8>> = none();                       // reject: const.expr (not `Literal`, so not evaluated)
const TEXT: [u32; 4] = squares();
fn handle() -> Static<[u32; 4]> { TEXT }                         // accept: RFC 0052, from a named constant
fn direct() -> Static<[u32; 4]> { squares() }                    // reject: no handle is formed from a call
```

`const.eval`, revised: A constant expression is evaluated once, when the
program is compiled, for the target it is compiled for, and with the
meaning its code has at run time. An evaluation that aborts is a compile
error at the constant expression; the error says what aborted and through
which calls. So is an evaluation that cannot go on. In code that
`const.eval.code` admits, that happens only when a fact the code assumes
is false for the values evaluated, whether a `trusted` declaration
assumes it or an `assume!` does; the error says that an assumed fact is
false, and where the evaluation stopped.

```
fn small(n: u32) -> u32 needs(&Abort) { if n > 10 { abort!() } n }
const A: u32 = small(3);        // accept
const B: u32 = small(30);       // reject: const.eval (aborts)

trusted "every index is below four" logic fn low(i: usize) -> @(i < 4);
fn at(i: usize) -> u8 { let h = low(i); [1u8, 2u8, 3u8, 4u8][i] }
const V: u8 = at(9);            // reject: const.eval (an assumed fact is false: 9 < 4)
```

r[const.eval.code]
The code a constant expression reaches is found after elaboration. It is
the expression itself and the body of every function that code already
reached calls or uses as a value, in whatever package the function is
declared, at the types and const arguments it is used with there. The
calls include those that an operator, a `for`, a dereference or the end
of a value's life stands for. Logical code is erased before evaluation
and is not reached. Every function reached has a body the compiler
checked, unless the compiler supplies the function
(`const.eval.supplied`): a constant expression reaches no function
imported from C and no other function declared without a body. This is
checked before anything is evaluated, so it does not depend on which
calls an evaluation would make.

Holding no permission but `Abort`, a constant expression is already kept
from allocating, from a `static mut` and from every function that needs
another permission, by the rules for `needs`.

```
use "stdlib.h" { trusted "C abs" fn abs(x: c_int) -> c_int; }
fn fresh() -> u32 needs(&mut Heap) { .. }
fn pick(c: bool, x: c_int) -> c_int { if c { abs(x) } else { x } }

const X: u32 = fresh();             // reject: no permission of type Heap
const Y: c_int = pick(false, 3);    // reject: const.eval.code (reaches `abs`, though this call would not make it)
```

r[const.eval.supplied]
The compiler supplies, and evaluates itself, the primitive operations of
the core on integers, `bool` and `char` (chapter 13), `size_of` and
`align_of` (`mod.std.builtin`), and `Static<T>::get` (RFC 0052). On `f32`
and `f64` it supplies every primitive operation of the core that RFC 0060
lists: `+`, `-`, `*`, `/`, `%`, `sqrt`, `mul_add`, negation, the
comparisons, rounding to an integral value, the conversions between the
two float types and between floats and integers, and `to_bits` and
`from_bits`, each with the exact result that RFC 0060 and
`ops.float.exact` give. An evaluation in which `+`, `-`, `*`, `/`, `%`,
`sqrt`, `mul_add`, a rounding to an integral value or a conversion
between the float types gives a NaN is a compile error at the constant
expression, since which NaN that would be at run time is not fixed; the
error names the operation. Negation and `from_bits` give known bits,
even for a NaN, and are never such an error. No
other operation on floats is supplied, and none comes from a C library.

```
const WORD: usize = size_of<usize>();           // accept
const H: f32 = 1.5;                             // accept
fn half(x: f32) -> f32 { x / 2.0 }
const Q: f32 = half(3.0);                       // accept: 1.5, the same bits as H
const INF: f32 = 1.0 / 0.0;                     // accept: positive infinity
const BELOW: bool = Q < 2.0;                    // accept: true
const ROOT: f64 = 2.0f64.sqrt();                // accept: correctly rounded
fn zero_by_zero() -> f32 { let z = 0.0f32; z / z }
const N: f32 = zero_by_zero();                  // reject: const.eval.supplied (the division gives a NaN)
```

r[ops.float.exact]
On `f32` and `f64`, the operators `+`, `-`, `*` and `/` give the result
IEEE 754 defines for binary32 and binary64, rounded to nearest with ties
to even, whenever that result is not a NaN. Subnormal results are kept,
an operation is never carried out at a wider precision, and a
multiplication and an addition written as `a * b + c` are never fused;
`mul_add` is the one operation that rounds once. Negation changes the
sign bit and nothing else. A comparison is the one IEEE 754 defines: a
NaN is unordered, and the two zeros are equal. None of these operations
aborts or needs a proof. This holds when the program runs, on every
target and backend, and when the compiler evaluates. Which NaN an
operation gives is not fixed by this rule.

What a proof knows of float arithmetic is RFC 0060's `types.float.model`.
A proof knows the bits of a float constant, as of any constant.

```
const Q: f32 = half(3.0);
fn bits() -> (r: u32) gives(@(r === 1069547520)) { Q.to_bits() }     // accept: 0x3FC00000, on every target
```

r[const.eval.bounds]
One evaluation is bounded at ten million steps, 256 MiB of values and
512 nested calls. An evaluation that exceeds a bound is a compile error
at the constant expression, which names the bound. A step is counted for
each call entered, for each iteration of a loop, and for each scalar that
an operation on a whole struct, enum or array touches: a copy of the
value, a comparison that the compiler makes itself, or an array of one
repeated value. Each element of an array that such an operation touches
counts at least one step, though the element holds no scalar. The bytes of values are the sizes of the local variables
of the calls in progress. A call is nested while it has not returned, and
the constant expression itself is not counted as a call.

r[const.eval.value]
A constant expression means the value it evaluates to. The program is
accepted, and behaves, exactly as it would with that value written as a
literal in the expression's place. A proof therefore knows the value
(`const.use`) and nothing more: what the contracts of the functions that
computed it say of their results is known inside the constant expression,
as in any body, and is not known of the constant.

The compiler gives the value to the core as a constant term, and the core
checks that term against the type of the expression's position, as it
checks a literal. That type is `Literal` (`const.expr`), so the value is
data with no proof and no permission in it, and the term is the whole of
it. Nothing the evaluator reports is believed beyond that.

```
const D: u32 = double(21);
fn a() -> (r: u32) gives(@(r === 42)) { D }                      // accept: D is 42

trusted "an example property" logic fn good(n: Nat) -> Prop;
trusted "an example fact" logic fn seven_is_good() -> @(good(7));
fn chosen() -> (r: u32) gives(@(good(r))) { let h = seven_is_good(); 7 }
const C: u32 = chosen();
fn b() -> (r: u32) gives(@(good(r))) { C }                       // reject: const.eval.value (C is 7; `good(7)` is not known here)
fn c() -> (r: u32) gives(@(good(r))) { let h = seven_is_good(); C }   // accept
```

r[const.eval.order]
What a constant expression needs is defined by what is written. It needs

- the value of every constant its code names, and of every static its
  code forms a handle to;
- the header of every declaration its code names, and of every
  implementation a call in its code is resolved to: the declaration's
  types, bounds and contract, without its body or initializer;
- the body of every function it reaches (`const.eval.code`);
- the layout of every type its code holds a value of or asks the size
  of;
- the value of every constant expression written in any header or
  layout above, and whatever a body above needs.

No constant expression needs its own value. Such a cycle is an error at
a constant expression on it, and the error shows the path. The order is
per declaration: nothing here waits for a module or a package as a
whole.

```
const A: usize = len_a();
fn len_a() -> usize { let b = [0u8; A]; 4 }     // reject: const.eval.order (A needs the body of len_a, which needs A)

const B: usize = len_b();
fn len_b() -> (r: usize) gives(@(r <= B)) { 4 } // reject: const.eval.order (B needs the header of len_b, which needs B)

const C: usize = D;
const D: usize = C;                             // reject: const.eval.order (C needs the value of D, which needs C)

static T: [u32; 4] = [first(), 2, 3, 4];
fn first() -> u32 { let h: Static<[u32; 4]> = T; h.get()[0] }   // reject: const.eval.order (T needs the body of first, which forms a handle to T)

const W: usize = width();
fn width() -> usize { 8 }
fn h(x: [u8; W]) {}                             // accept: h needs W, W needs width, width needs nothing
```

r[const.eval.spec]
A constant expression written in a spec (RFC 0051) reaches no body
written inside an implementation. So the value of a constant that a spec
declares follows from specs, as RFC 0051 says a module's signature does.

```
spec mod ring {
    pub fn width() -> usize { 8 }
    pub fn depth() -> usize;
    pub const W: usize = width();               // accept: the body is in the spec
    pub const D: usize = depth();               // reject: const.eval.spec (the body of depth is in the implementation)
}
impl mod ring { fn depth() -> usize { 4 } }
```

`const.use`, revised: A constant is used in three ways. In runtime code
it is a value; a use copies it, and the data is read-only in the compiled
program. As a const argument, an array length or a count it is its value.
In logical code it is its model, and its value is known: evaluation sees
through it.

`static.item` is unchanged: its initializer is a constant expression, in
the sense above.

## Constants in implementations

r[const.assoc]
An inherent `impl` block may declare a constant: `pub const MAX: usize =
e;` in `impl usize { .. }`. It is named by the block's type and its own
name, `usize::MAX`, and is in every other respect a constant item
(`const.item`, `const.expr`, `const.use`): its initializer is a constant
expression, it is evaluated once, and a proof knows its value. Its
visibility is written as a member's is. The block has no generic
parameters, so the constant has one value. A trait declares no constant,
and a type parameter has none: `T::MAX` names nothing.

```
struct Page {}
impl Page { pub const SIZE: usize = 4096; }
fn buffer() -> [u8; Page::SIZE] { [0u8; Page::SIZE] }           // accept
fn add(a: usize, b: usize) -> (r: usize)
    needs(@(a + b <= usize::MAX)) gives(@(r === a + b)) { a + b }  // accept
fn narrow() -> u32 { usize::MAX }                                 // reject: expected `u32`, found `usize`
impl<T> Wrap<T> { const FOUR: usize = 4; }                        // reject: const.assoc (a generic block)
fn top<T>() -> usize { T::MAX }                                   // reject: const.assoc (no constant on a type parameter)
```

r[const.assoc.target]
The constants `MIN` and `MAX` that `std` declares for `usize` and `isize`
have the values of the selected target (`types.target.proofs`): `std`
writes their initializers as constant expressions that the compiler
evaluates for that target, such as `!0usize`, and never as literals of
one width. On a target with 32-bit pointers `usize::MAX` is 4294967295.

## Const parameters

`types.param.const`, revised: A const parameter is declared `const N: T`
in the generic parameter list of a function, struct, enum, union, trait,
implementation or type alias. `T` is a type that is `Literal` and
`Structural`, is not `str` or a slice, and mentions no generic parameter.

```
struct Ring<const N: usize> { buf: [u8; N], head: usize }
struct Flag<const ON: bool, const C: char, const AT: (u8, u8)> {}     // accept
struct Named<const NAME: Static<str>> {}                              // accept
struct Scale<const F: f32> {}                                         // reject: types.param.const (not Structural)
struct Text<const S: str> {}                                          // reject: types.param.const (`str` has no values of its own)
struct Tagged<T: Literal + Structural, const X: T> { v: T }           // reject: types.param.const (mentions T)
```

r[types.param.const.value]
In the declaration it belongs to, a const parameter is a value of its
type, the same value at every use of its name. In runtime code the name
is an expression that gives a copy of the value, as the name of a
constant does (`const.use`); it is not a place. In logical code it is
that value's model.

```
fn capacity<const N: usize>(r: &Ring<N>) -> (c: usize) gives(@(c === N)) { N }      // accept
fn set<const N: usize>() { N = 3; }                                                 // reject: types.param.const.value (not a place)
```

r[types.arg.const]
The argument for a const parameter is a const argument of the parameter's
type. It is a const parameter in scope, or a constant expression. The
parameter is written as its name alone, or as a block that holds only
that name. Among generic arguments a constant expression is written as a
literal, a negated number, the path of a constant, or a block; as an
array length or count it is any expression. An expression that computes
with a const parameter is neither: it is a constant expression that names
a generic parameter, which `const.expr` rejects. A const argument is a
position where a value of the parameter's type is expected, which adds
one position to those of RFC 0052's `types.static.form`: for a parameter
of type `Static<T>` the argument is what that rule forms a handle from.

```
const LIMIT: usize = 8;
fn id<const N: usize>(a: [u8; N]) -> [u8; N] { a }

fn uses<const N: usize>(a: [u8; N], b: [u8; LIMIT * 2]) {
    let p = id<N>(a);                   // accept: a parameter, alone
    let p2 = id<{ N }>(p);              // accept: the same
    let q = id<{ LIMIT * 2 }>(b);       // accept: a constant expression
    let r: Ring<4> = ..;                // accept
    let s: [u8; N + 1] = ..;            // reject: const.expr
    let t: Ring<true> = ..;             // reject: types.arg.const (`bool` where `usize` is expected)
}
```

r[types.arg.const.same]
Two const arguments are the same when both are the same const parameter,
or when both are constant expressions and `==` holds of their values,
which for a `Structural` type is when the two values have one snapshot. A
const parameter is not the same as another const parameter or as any
value, whatever is known of them. Two types are the same only if their
const arguments are the same, position by position.

```
const FOUR: usize = 2 + 2;
fn a(x: [u8; 4]) -> [u8; FOUR] { x }                                          // accept: both are 4
fn b<const N: usize>(x: [u8; N]) -> [u8; 4] needs(@(N == 4)) { x }            // reject: types.arg.const.same
fn c<const N: usize, const M: usize>(x: [u8; N]) -> [u8; M] needs(@(N == M)) { x }   // reject: types.arg.const.same
const NORTH: Static<str> = "north";
fn d(x: Named<"north">) -> Named<NORTH> { x }                                 // accept: one text, wherever it is stored
```

r[types.arg.const.infer]
A const argument that a use does not write is determined as a type
argument is: from the types of the use's arguments and the type expected
of its result. No proposition determines one; a `needs` that relates
const parameters is checked once they are known. A const argument that
nothing determines is an error at the use.

```
fn concat<const N: usize, const M: usize, const K: usize>(a: [u8; N], b: [u8; M]) -> [u8; K]
    needs(@(K == N + M)) { .. }

fn f(a: [u8; 3], b: [u8; 4]) {
    let c: [u8; 7] = concat(a, b);      // accept: K is 7 from the expected type
    let d = concat(a, b);               // reject: types.arg.const.infer (nothing determines K)
}
```

`types.array`, revised: `[T; n]` is a fixed-size array of `n` elements.
`n` is a const argument of type `usize` (`types.arg.const`). The array is
a value type, and is `Copy` when `T` is. Its layout is
implementation-defined unless a supported extern representation is
specified.

r[types.array.count]
In an array value `[e; n]`, of `n` copies of `e`, the count `n` is a
const argument of type `usize`, as the length of an array type is.

```
fn zeros<const N: usize>() -> [u8; N] { [0u8; N] }           // accept
const W: u32 = 4;
fn some() -> u8 { let a = [0u8; W]; 0 }                      // reject: types.array.count (`u32` where `usize` is expected)
```

r[types.layout.fits]
The size of a type is at most the size of the largest object of the
target, which is at most `isize::MAX` bytes. A type whose size is known
where it is written is checked there. A type that mentions a generic
parameter is checked at each use that gives the declaration arguments
without parameters, and through every declaration that use reaches with
those arguments. A type that does not fit is an error at that use, which
names the type and the declaration it is written in. The check is made
under both strategies of `gen.compile`, so no shared body computes a
layout that does not fit.

The types of a declaration, for this rule, are the types its header
writes and the type of every value its body holds, written or inferred,
the environment of a closure among them. What a use reaches is what
`gen.recursion` follows: the declarations that the declaration's own
uses name, the implementations those resolve to, and the associated
types they give, each with the arguments it gets. A declaration records
its types and its uses when it is checked, and a use reads the records;
no body is checked again. The verdict on a use can therefore change when
the body of a declaration it reaches changes, in another package too.

```
fn fill<const N: usize>() -> u64 { let a = [0u64; N]; 0 }
fn outer<const M: usize>() -> u64 { fill<M>() }
const BIG: usize = usize::MAX / 8 + 2;

fn ok() -> u64 { fill<16>() }                   // accept
fn too_big() -> u64 { fill<BIG>() }             // reject: types.layout.fits (`[u64; N]` in fill)
fn through() -> u64 { outer<BIG>() }            // reject: types.layout.fits (the same type, reached through outer)

const HALF: usize = usize::MAX / 2;
struct Two<const N: usize> { a: [u8; N], b: [u8; N] }
fn two(x: &Two<HALF>) {}                        // reject: types.layout.fits (each field fits, the struct does not)
fn four<T>() -> usize { size_of<[T; 4]>() }
fn wide() -> usize { four<[u8; HALF]>() }       // reject: types.layout.fits (`[T; 4]` in four)
```

## Generic declarations

r[gen.const.once]
A declaration with a const parameter is checked once, with the parameter
standing for any value of its type. A use checks what the declaration
states of its parameters, which is its bounds and its `needs`, with the
argument in the parameter's place, and that its types fit
(`types.layout.fits`). It checks no body again. A fact about a const
parameter that a body relies on therefore comes from the declaration:
from its `needs`, or from a proof that one of its arguments holds. A branch on a const parameter is an ordinary branch: both sides
are checked for every value.

```
fn first<const N: usize>(a: &[u32; N]) -> u32 { a[0] }                        // reject: gen.const.once (0 < N is not known)
fn head<const N: usize>(a: &[u32; N]) -> u32 needs(@(N > 0)) { a[0] }         // accept
fn one(a: &[u32; 4]) -> u32 { head(a) }                                       // accept: 4 > 0
fn none(a: &[u32; 0]) -> u32 { head(a) }                                      // reject: the `needs` of head
fn pick<const N: usize>(a: &[u8; N]) -> u8 { if N == 0 { 0 } else { a[1] } }  // reject: gen.const.once (1 < N is not known in the second branch)
```

r[gen.impl.const]
In the head of an `impl` block, with a trait or without one, every const
argument is a const parameter of the block, and each parameter is
written there exactly once. So const arguments take no part in finding
an implementation or a member, as RFC 0044 says: what is found for a
type is found for every value of its const arguments, and the value of a
const argument never chooses code.

```
trait Name { fn name(&self) -> u32; }
impl<const N: usize> Name for [u8; N] { .. }            // accept
fn f(a: &[u8; 4]) -> u32 { a.name() }                   // accept: the one implementation, with N as 4
fn g<const N: usize>(a: &[u8; N]) -> u32 { a.name() }   // accept: the same implementation

struct Tag<const N: u8> {}
struct Pair<const A: u8, const B: u8> {}
impl Name for Tag<1> { .. }                     // reject: gen.impl.const (a value in the head)
impl Tag<1> { fn one(&self) -> u32 { 1 } }      // reject: gen.impl.const (the same, with no trait)
impl<const N: u8> Name for Pair<N, N> { .. }    // reject: gen.impl.const (N is written twice)
impl<const N: u8> Name for u32 { .. }           // reject: gen.impl.const (N is not in the head)
fn one(t: &Tag<1>) -> u32 { 1 }                 // accept: a function may be for one value
```

`gen.impl.coherence`, revised in one clause: Implementations of one
trait may not have overlapping receiver and ordinary trait-argument
patterns, ignoring logical indices and const arguments.

```
impl<const N: usize> Name for [u16; N] { .. }   // accept: `[u8; N]` and `[u16; N]` differ in a type
impl<const M: usize> Name for [u8; M] { .. }    // reject: gen.impl.coherence (the name of the parameter separates nothing)
```

r[gen.compile.const]
A const parameter exists when the program runs, and the two strategies of
`gen.compile` give a declaration that has one a single meaning. A
specialized instance has the value in the parameter's place. A shared
body takes each const parameter as an argument of the parameter's type,
and computes the layout of a type that mentions one from that argument,
as it computes the layout of a type that mentions a type parameter from a
witness. The value of a const argument selects no code when the program
is compiled: a branch on one is an ordinary branch, and an
implementation is the same for every value (`gen.impl.const`).

```
fn last<const N: usize>(a: &[u8; N]) -> u8 needs(@(N > 0)) { a[N - 1] }
fn main() -> u8 { last(&[5u8, 6u8, 7u8]) }      // 7, under either strategy
```

`gen.compile`, revised in one sentence: Code is checked against the
signatures of what it uses (`mod.check`), except for explicit proof-body
dependencies under chapter 22, for the bodies a constant expression
reaches, and for the records of types that `types.layout.fits` reads.

## Modules

A constant's value is part of what its dependents are checked against,
and computing it runs bodies. Whether a type fits can depend on a type
that a body forms. Three rules of chapter 16 say that a signature needs
no body, so they are revised.

`mod.declaration.complete`, revised in one sentence: An item's exported
guarantees come from its declaration: types, contract, class, visibility
and, for a type, fields, layout and model; for a constant or a static,
and for each constant expression written in a declaration, the value it
evaluates to; and for a generic declaration, the record of its types and
uses that `types.layout.fits` reads.

`mod.check`, revised in two sentences: Each item is checked against
declarations, without checking other runtime bodies, except that a
constant expression is evaluated by running the bodies it reaches
(`const.eval.code`), and that a use which gives arguments without
parameters reads the records of the declarations it reaches
(`types.layout.fits`). An edit to a runtime body rechecks that body, and
evaluates again each constant expression that reaches it; what depends on
such a constant expression is checked again only if its value changed,
and a use that reaches the body is checked again only if the body's
record changed.

`mod.signature`, revised in two sentences: Signatures are produced from
declarations, the values of the constant expressions written in them and
the records `types.layout.fits` reads, before runtime bodies are checked,
except the bodies those constant expressions reach, which are checked
first. A signature is produced declaration by declaration, in the order
`const.eval.order` allows, so that two modules may each hold a constant
that runs a function of the other.

```
// package dep
pub const WIDTH: usize = width();
fn width() -> usize { 8 }                       // changing this body to { 16 } changes dep's signature
pub fn zeros() -> [u8; WIDTH] { [0u8; WIDTH] }

// package app
fn f() -> [u8; 8] { dep::zeros() }              // accept while WIDTH is 8; an error at this line when it is 16
```

## Compilation

r[const.compile]
A use of a constant in runtime code compiles to its value. A constant
whose value is a scalar is written in place at each use. A constant of
any other type may instead be placed once in the program's read-only
data and copied from there; the program cannot tell which, since the
data is never written and the address of a constant is never taken.

## The core

r[core.syntax.const]
The core writes const parameters and const arguments as follows. A
declaration's parameters are its type parameters, then its const
parameters, then its logical parameters, and an application gives
arguments in the same three groups. A logical type takes no const
parameter: a logical declaration that is indexed by a value takes it as a
logical parameter of type `Snap T`.

```
c ::= v | n                                   a const argument: a constant value, or a const parameter
T ::= ..
    | [T; c]                                  an array; c of type usize
    | S<T..; c..; t..>                        a struct, enum or union applied to types, const arguments and logical indices
    | I::N<T, U..; c..; u..; t..>             an associated type application
o ::= ..
    | n                                       the value of a const parameter

fn f<a..; n: T..; x: A..>(..)                 a function's generic parameters
```

r[core.syntax.const.item]
A constant is a declaration of the core with its type and its value:
`const c: T = v`, where `v` is a constant value. The compiler writes
the value the evaluation gave (`const.eval.value`); it writes no
initializer. A constant declared in an `impl` block is a declaration of
this form under its path.

```
const c: T = v                                a constant declaration
o ::= ..
    | c                                       the value of a constant
```

r[core.check.const.item]
A constant declaration is well formed when `v` is a constant value of
type `T` and `T` is `Literal`. The operand `c` has type `T` and content
`v`: evaluation in the logic sees through it, as `const.use` says.

r[core.check.const]
While a declaration with a const parameter `n: T` is checked, `n` is in
`L` as a logical variable of type `Snap T`. The operand `n` has type `T`
and content `n`. A const argument is well formed when it is a const
parameter in scope, or a constant value, of the type its position needs.
Two const arguments are equal only when they are the same parameter or
the same value. A use of the declaration puts each const argument in its
parameter's place in types and that argument's content in its place in
terms. The length of `[T; c]` in `core.check.element` and
`core.check.len` is the content of `c`.
