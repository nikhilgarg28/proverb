# 58. Proposed: const parameters and constant evaluation (RFC 0058)

**Every rule in this chapter is proposed by
[RFC 0058](../design/rfcs/0058-const-parameters.md), a draft. None is
accepted and none is implemented.** If the RFC is accepted, the `const.`
rules replace and follow `const.expr` and `const.eval` in chapter 3, the
`types.` rules replace and follow `types.param.const` and `types.array` in
chapter 2, the `gen.` rules join chapter 17, and the `core.` rules join
chapter 13.

The chapter uses `Literal`, `Structural` and `Static<T>` from RFC 0052,
the root permission `Abort` from RFC 0003, and the grammar of RFC 0028.
It changes no grammar.

## Constant expressions

`const.expr`, revised: A constant expression is an expression whose
value the compiler computes. The initializer of a `const` or of a
`static` is one. So is the length of an array type, the count of an array
value, and a const argument, unless it is a const parameter written alone
(`types.arg.const`). A constant expression is any expression of the
language. It is checked as the body of a function that has no parameters,
returns the expression's type and has `needs(&Abort)` and no other
`needs`. That type is `Literal`. The expression names no local variable
or parameter of a function it is written in, and no generic parameter of
a declaration it is written in.

So a constant expression may contain blocks, branches, loops, local
variables and calls, and each proof obligation in it is met where it is
written, as in any body.

```
fn double(n: u32) -> (r: u32) needs(@(n < 1000)) gives(@(r === n * 2)) { n * 2 }

const BLOCK: usize = 4096;
const MASK: usize = BLOCK - 1;
const D: u32 = double(21);                                       // accept: a call
const P: u32 = { let mut x = 1u32; while x < 100 { x = x.wrapping_mul(2); } x };   // accept: a loop
static TABLE: [u32; 4] = squares();                              // accept
fn f(n: usize) { let a = [0u8; n]; }                             // reject: const.expr (a parameter)
fn g<T>() { let a = [0u8; size_of<T>()]; }                       // reject: const.expr (a generic parameter)
```

`const.eval`, revised: A constant expression is evaluated once, when the
program is compiled, for the target it is compiled for, and with the
meaning its code has at run time. An evaluation that aborts is a compile
error at the constant expression; the error says what aborted and through
which calls.

```
fn small(n: u32) -> u32 needs(&Abort) { if n > 10 { abort!() } n }
const A: u32 = small(3);        // accept
const B: u32 = small(30);       // reject: const.eval
```

r[const.eval.code]
A constant expression holds no permission but `Abort`, so the rules for
`needs` keep it from allocating, from a `static mut` and from every
function that needs another permission. Beyond that, the code it reaches
calls no function whose contract is assumed: a function imported from C,
a `trusted` function, or any other function declared without a body. The
code it reaches is the expression itself
and the body of every function called or named in code already reached,
at the types and const arguments it is used with there. One kind of
function without a body is the exception: a function the standard library
declares as a primitive operation of the core (chapter 13), which the
compiler evaluates itself. It evaluates no operation on floats.
Logical code is erased before evaluation and is not code reached. This is
checked before anything is evaluated, so it does not depend on which
calls an evaluation would make.

```
use "stdlib.h" { trusted "C abs" fn abs(x: c_int) -> c_int; }
fn fresh() -> u32 needs(&mut Heap) { .. }
fn pick(c: bool, x: c_int) -> c_int { if c { abs(x) } else { x } }

const X: u32 = fresh();             // reject: no permission of type Heap
const Y: c_int = pick(false, 3);    // reject: const.eval.code (reaches `abs`, though this call would not make it)
```

r[const.eval.bounds]
One evaluation is bounded at ten million steps, 256 MiB of values and
512 nested calls. An evaluation that exceeds a bound is a compile error
at the constant expression, which names the bound. A step is counted for
each call entered, for each iteration of a loop, and for each scalar that
an operation on a whole struct, enum or array touches: a copy of the
value, a comparison of two, or an array of one repeated value. The bytes
of values are the sizes of the local variables of the calls in progress.
A call is nested while it has not returned.

r[const.eval.value]
A constant expression means the value it evaluates to. The program is
accepted, and behaves, exactly as it would with that value written as a
literal in the expression's place. A proof therefore knows the value
(`const.use`) and nothing more: what the contracts of the functions that
computed it say of their results is known inside the constant expression,
as in any body, and is not known of the constant.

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
The value of a constant expression may be needed to check another
declaration: to compare two types, or to evaluate another constant
expression. Evaluating a constant expression never needs its own value,
whether through another constant, through a type written in the code it
reaches, or through a layout that `size_of` asks for. Such a cycle is an
error at a constant expression on it, and the error shows the path.

```
const A: usize = len_a();
fn len_a() -> usize { let b = [0u8; A]; 4 }     // reject: const.eval.order (A needs len_a, whose body needs A)

const W: usize = width();
fn width() -> usize { 8 }
fn h(x: [u8; W]) {}                              // accept: h needs W, W needs width, width needs nothing
```

`const.use` is unchanged: in runtime code a constant is a value, as a
const argument or an array length it is that value, and in logical code
it is its model, which is known. `static.item` is unchanged: its
initializer is a constant expression, in the sense above.

## Const parameters

`types.param.const`, revised: A const parameter is declared `const N: T`
in the generic parameter list of a function, struct, enum, union, trait,
implementation or type alias. `T` is a type that is `Literal` and
`Structural` and mentions no generic parameter.

```
struct Ring<const N: usize> { buf: [u8; N], head: usize }
struct Flag<const ON: bool, const C: char, const AT: (u8, u8)> {}     // accept
struct Scale<const F: f32> {}                                         // reject: types.param.const (not Structural)
struct Tagged<T, const X: T> {}                                       // reject: types.param.const (mentions T)
```

r[types.param.const.value]
In the declaration it belongs to, a const parameter is a value of its
type, the same value at every use of its name. In runtime code the name
is an expression that gives a copy of the value, as the name of a
constant does (`const.use`); it is not a place. In logical code it is
that value's model. It is written alone as a const argument
(`types.arg.const`), and it is no part of a constant expression
(`const.expr`).

```
fn capacity<const N: usize>(r: &Ring<N>) -> (c: usize) gives(@(c === N)) { N }      // accept
fn twice<const N: usize>() -> usize { const K: usize = N; K }                       // reject: const.expr
```

r[types.arg.const]
The argument for a const parameter is a const argument of the parameter's
type. It is a const parameter in scope, written as its name alone, or a
constant expression. Among generic arguments a constant expression is
written as a literal, a negated number, the path of a constant, or a
block; as an array length or count it is any expression.

```
const LIMIT: usize = 8;
fn id<const N: usize>(a: [u8; N]) -> [u8; N] { a }

fn uses<const N: usize>(a: [u8; N], b: [u8; LIMIT * 2]) {
    let p = id<N>(a);                   // accept: a parameter, alone
    let q = id<{ LIMIT * 2 }>(b);       // accept: a constant expression
    let r: Ring<4> = ..;                // accept
    let s: [u8; N + 1] = ..;            // reject: types.arg.const (neither a parameter alone nor a constant expression)
}
```

r[types.arg.const.same]
Two const arguments are the same when both are the same const parameter,
or when both are constant expressions whose values are equal part for
part, which for a `Structural` type is when `==` holds. A const parameter
is not the same as another const parameter or as any value, whatever is
known of them. Two types are the same only if their const arguments are
the same, position by position.

```
const FOUR: usize = 2 + 2;
fn a(x: [u8; 4]) -> [u8; FOUR] { x }                                          // accept: both are 4
fn b<const N: usize>(x: [u8; N]) -> [u8; 4] needs(@(N == 4)) { x }            // reject: types.arg.const.same
fn c<const N: usize, const M: usize>(x: [u8; N]) -> [u8; M] needs(@(N == M)) { x }   // reject: types.arg.const.same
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
fn some(n: usize) -> u8 { let a = [0u8; n]; 0 }              // reject: types.array.count
```

## Generic declarations

r[gen.const.once]
A declaration with a const parameter is checked once, with the parameter
standing for any value of its type. A use checks what the declaration
states of its parameters, which is its bounds and its `needs`, with the
argument in the parameter's place, and checks no body again. A fact about
a const parameter that a body relies on is therefore stated: in the
function's `needs`, or by a field of proof type in a struct that has the
parameter.

```
fn first<const N: usize>(a: &[u32; N]) -> u32 { a[0] }                        // reject: gen.const.once (0 < N is not known)
fn head<const N: usize>(a: &[u32; N]) -> u32 needs(@(N > 0)) { a[0] }         // accept
fn one(a: &[u32; 4]) -> u32 { head(a) }                                       // accept: 4 > 0
fn none(a: &[u32; 0]) -> u32 { head(a) }                                      // reject: the `needs` of head
```

r[gen.impl.const]
In the head of an implementation, a const argument that is a value
applies to that value, and one that is a const parameter of the
implementation applies to every value. Finding the implementation for a
type compares const arguments by `types.arg.const.same`, and two
implementations overlap (`gen.impl.coherence`) when some type has both.

```
struct Tag<const N: u8> {}
trait Name { fn name(&self) -> u32; }
impl Name for Tag<1> { .. }
impl Name for Tag<2> { .. }                     // accept: no type has both
impl<const N: u8> Name for Tag<N> { .. }        // reject: gen.impl.const (Tag<1> has two)
```

r[gen.compile.const]
A const parameter exists when the program runs, and the two strategies of
`gen.compile` give a declaration that has one a single meaning. A
specialized instance has the value in the parameter's place. A shared
body takes each const parameter as an argument of the parameter's type,
and computes the layout of a type that mentions one from that argument,
as it computes the layout of a type that mentions a type parameter from a
witness. The value of a const parameter selects no code when the program
is compiled: a branch on one is an ordinary branch, and both sides are
checked for every value.

```
fn last<const N: usize>(a: &[u8; N]) -> u8 needs(@(N > 0)) { a[N - 1] }
fn main() -> u8 { last(&[5u8, 6u8, 7u8]) }      // 7, under either strategy
```

## The core

r[core.syntax.const]
The core writes const parameters and const arguments as follows. A
declaration's parameters are its type parameters, then its const
parameters, then its logical parameters, and an application gives
arguments in the same three groups.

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
