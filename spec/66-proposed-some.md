# 66. Proposed: `Some`, the static trait value type (RFC 0066)

**Every rule in this chapter is proposed by
[RFC 0066](../design/rfcs/0066-some.md). None is accepted and none is
implemented.** If the RFC is accepted, the rules move to chapter 23 after
`gen.any.compile`, under a heading of their own.

`Some<|S: B| -> Body>` is written as a trait value type is
([gen.any.type](23-trait-values.md)) and means the same thing to the code
that sees it: a value of `Body` for some type `S` that satisfies `B`, with
nothing known of `S` but `B`. The difference is where `S` lives. A value of
an `Any` type carries its witnesses' tables when the program runs. A value
of a `Some` type carries nothing: the compiler knows its hidden type at
every place it compiles, and only the code that reads the type is kept from
knowing it.

## The type

r[gen.some.type]
`Some<|S: B, ..| -> Body>` is a *static trait value type*. Its binders,
their bounds and its body are as for `Any` (`gen.any.type`), and two
written `Some` types are the same written type under the same conditions.
`Some` is a name in the prelude, not a keyword, in the namespace of types;
the variant `Some` of `Option` is in the namespace of values, and neither
hides the other. `gen.any.layout`, `gen.any.closed` and `gen.any.fn-type`
do not apply to a `Some` type: its body may hold a hidden type inline, its
hidden types need not be `Closed`, and its body may hold a hidden type at a
call boundary. A `Some` type belongs to a class (`Copy`, `Discard`) when its
body does with each binder an opaque type (`gen.some.opaque`): `Some<|T: B|
-> FieldOf<S, T>>` is `Copy` because every code type is.

```
fn evens(n: u32) -> Some<|S: Iterator<Item = u32>| -> S> { Evens { i: 0, n } }   // accepted
fn pair() -> Some<|S: Show| -> (S, S)> { (Num { n: 1 }, Num { n: 2 }) }        // accepted: held inline
```

r[gen.some.position]
A `Some` type may be written as, or inside, the type of a parameter of a
function, the result type of a function, and the type a `let` states.
It may not be written in a field, a variant, a type alias, a static, a
constant, a generic argument of a call or a path, the body or a bound of
another `Some` or `Any` type, a closure's parameter or result, or a
function pointer type. A trait method's own signature, and an
implementation's signature of a trait method, may not mention one.

```
struct Holder { it: Some<|S: Iterator| -> S> }    // rejected: gen.some.position
fn wrap() -> Option<Some<|S: Show| -> S>> { .. }  // accepted: inside a result type
```

## Hiding

r[gen.some.hide]
A value is hidden in a `Some` type where its type is checked against one:
a returned value against the result type, an argument against a
parameter's type, a `let`'s initializer against the type the `let`
states. The value's type must be the body with each binder replaced by a
type, found by matching as for `gen.any.construct`. The written `Some` type
is the expected type of the value, so an expression typed by its target,
such as `f.require()` (`macro.require` of RFC 0016), takes it: a
parameter's written type is expected of its argument before the
parameter's binders are inferred. Each type the binders are replaced by, the
*hidden type*, must satisfy its bound there, `Discard` included unless the
bound has `?Discard`. Hiding has no written form and no run-time effect.
There is no constructor and no pattern of a `Some` type: `Some(e)` and the
pattern `Some(p)` are `Option`'s variant.

r[gen.some.opaque]
Where a value of a `Some` type is used, each binder is an *opaque type*: a
type that satisfies the binder's bound and nothing else, as a type
parameter with that bound does. No equality with another type is learned
from it: not from the body of the function that produced it, not from a
comparison and not from the order of the code. Its model is opaque
(`gen.any.model`). An opaque type may be hidden again in a `Some` or an
`Any` type whose bound it satisfies.

r[gen.some.param]
A `Some` type in the type of a parameter makes the function generic: each
binder is a type parameter of the function, with the binder's bound, that
no caller names and every call infers from its argument. The function is
checked once, with each such parameter opaque, and called as a generic
function is (`gen.compile`). A function with such a parameter has no
address unless every such parameter is inferred from the expected
pointer type (`fn.pointer.from`).

```
fn show_all(x: Some<|S: Show| -> Vec<S>>) -> u32 { .. }   // as fn show_all<S: Show>(x: Vec<S>)
```

r[gen.some.result]
A `Some` type in a function's result type is fixed by the function: every
returned value is hidden in it (`gen.some.hide`), and in run-time code every
`return`, and the tail, gives the same hidden type for each binder, up to
the function's own type and const parameters. The hidden type may mention
the function's type and const parameters. Every open logical name it
mentions must be mentioned by the function's signature, as `gen.any.keys`
requires of a constructed trait value type. A function whose hidden type
depends on a `Some` result of its own, directly or through other
functions, is rejected.

```
fn count(n: u32) -> Some<|S: Show| -> S> { if n > 0 { Num { n } } else { Text { s: "none" } } }   // rejected: two hidden types
```

r[gen.some.let]
`let x: T = e;`, where `T` mentions a `Some` type, hides `e`'s value in it.
In the rest of the block each binder of that `Some` is an opaque type of
its own, apart from every other opaque type. The block is typed once, so a
`let` in a loop body has one opaque type for every iteration; in run-time
code every iteration hides the same type, and during compile-time
evaluation each execution of the `let` hides the type of its own value
(`gen.some.compile-time`).

## Identity

r[gen.some.identity]
Two opaque types are the same type exactly when one of these holds:

- both come from the result of the same run-time function at the same
  generic arguments, the same binder of the same `Some` at the same
  position in its result type;
- they are the same binder of the same `let` (`gen.some.let`).

A function is *run-time* unless it is compile-time only
(`macro.fn` of RFC 0016, proposed: its signature mentions a code type).
The result of a compile-time-only function has an opaque type of its own
for each call: each value has its own hidden type, and two calls, or one
call in two iterations of a loop, give different opaque types.

```
let a = evens(3);
let b = evens(4);
a = b;                        // accepted: the same function at the same arguments
let c: Some<|S: Iterator<Item = u32>| -> S> = evens(5);
a = c;                        // rejected: the let's own opaque type
```

## Compilation

r[gen.some.compile]
A `Some` value has no representation of its own when the program runs: it
is a value of the body at its hidden types. Code that holds one is compiled
at the hidden types, which are known where it is compiled: from the
result of the function that produced it, at the generic arguments of the
call, or from the argument of a call. A shared generic body
(`elab.dictionary`) receives a hidden type's record as it receives a type
parameter's.

r[gen.some.compile-time]
During compile-time evaluation (`const.eval.code`, RFC 0058) a value of a
`Some` type holds its hidden types with it, and each value may hide
different types. Code that handles it is typed once, with each binder
opaque, wherever it runs. A `Some` value placed in a template is the value
it hides (`macro.template.splice` of RFC 0016).

r[gen.some.core]
The core calculus has no `Some` type. Elaboration replaces each opaque type
of a function's result by an abstract type named for the function, its
generic arguments and the binder's position, with the binder's bound; the
core checks a caller with it as it checks code with a type parameter, and
erasure replaces it by the hidden type the function's body gives. A
parameter's `Some` is the type parameter of `gen.some.param`; a `let`'s
binder is the initializer's type.
