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
written `Some` types are the same written type under the same conditions,
which matters only where written types are compared, as a spec's
restatement of a signature is (`mod.spec.restate`). Every binder is a type
binder: a `Some` has no logical or const binder. `Some` is declared by rule
in `std::any` beside `Any` and is in the prelude (`mod.prelude`), in the
namespace of types; the binder form of `syntax.any.type` is read after the
prelude's `Some` as after the prelude's `Any`. It is not a keyword. The
variant `Some` of `Option` is in the namespace of values, and neither
hides the other. `gen.any.layout`, `gen.any.closed` and `gen.any.fn-type`
do not apply to a `Some` type: its body may hold a hidden type inline, its
hidden types need not be `Closed`, and its body may hold a hidden type at a
call boundary. A `Some` type belongs to a class (`Copy`, `Discard`) when its
body does with each binder an opaque type (`gen.some.opaque`), so a class
of the hidden type does not show through: `Some<|T: B| -> FieldOf<S, T>>`
is `Copy` because every code type is, and `Some<|S: Show| -> S>` is not
`Copy` even when it hides `u32`.

```
fn evens(n: u32) -> Some<|S: Iterator<Item = u32>| -> S> { Evens { i: 0, n } }   // accepted
fn pair() -> Some<|S: Show| -> (S, S)> { (Num { n: 1 }, Num { n: 2 }) }        // accepted: held inline
fn live() -> Some<|k: Lifetime| -> Token<k>> { .. }                               // rejected: a logical binder
```

r[gen.some.position]
A `Some` type may be written as, or inside, the type of a parameter of a
run-time or compile-time-only function (`gen.some.identity`), the result
type of such a function, and the type a `let` states; `Option<Some<..>>`
in a result is inside it. It may not be written in a field, a variant, a
type alias, a static, a constant, a generic argument written in an
expression (`f::<..>`, `Path::<..>`), the body or a bound of another
`Some` or `Any` type, a closure's parameter or result, a function pointer
type, or the signature of a `logic fn`. A trait method's own signature,
and an implementation's signature of a trait method, may not mention one:
an associated type does that job. A function whose result type mentions a
`Some` type has a body in its own package: it is not `trusted` without a
body, `extern`, or pending (`mod.std.pending`); a spec declares it
(`mod.spec.restate`) and its implementation module gives the body.

```
struct Holder { it: Some<|S: Iterator| -> S> }    // rejected: gen.some.position
fn wrap() -> Option<Some<|S: Show| -> S>> { .. }  // accepted: inside a result type
trait Make { fn make() -> Some<|S: Show| -> S>; }   // rejected: use an associated type
```

## Hiding

r[gen.some.hide]
A value is hidden in a `Some` type where its type is checked against one:
a returned value against the result type, an argument against a
parameter's type, a `let`'s initializer against the type the `let`
states. The whole checked type is matched at once: the value's type must be
the written type with each binder replaced by a type, found by matching as
for `gen.any.construct`, so `Some(Num { n: 1 })` returned at
`Option<Some<|S: Show| -> S>>` hides `Num` in the variant's argument. While
the value is typed, the written type is its expected type with each binder
an inference variable that carries the binder's bound, so an expression
typed by its target, such as `f.require()` (`macro.require` of RFC 0016),
takes it; a parameter's written type is expected of its argument in the
same way. Each type a binder is replaced by, the *hidden type*, must satisfy
the binder's bound, `Discard` included unless the bound has `?Discard`. In
run-time code that is checked where the value is hidden. During
compile-time evaluation a hidden type that depends on a compile-time value,
such as a field's type, is checked where evaluation produces the value,
and a failure rejects the use being evaluated, at the hiding expression. Hiding has no written form and no run-time effect.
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

For `gen.any.closed`, `gen.any.keys` and `fn.pointer.generic`, an opaque
type is a name that mentions what stands behind it, and is open or closed
as that is: an opaque type of a function's result mentions exactly what
the generic arguments of the call mention, so it is closed, and `Closed`,
when they are; a binder of a parameter's `Some` is a type parameter of the
function (`gen.some.param`) and is open unless its bound includes
`Closed`; an opaque type of a `let` mentions what its hidden type mentions,
and during compile-time evaluation is open.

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
returned value is hidden in it (`gen.some.hide`). In a run-time function
every `return`, and the tail, gives the same hidden type for each binder,
written in terms of the function's generic parameters (those of an
enclosing implementation included), so a call at given generic arguments
hides that type with the arguments substituted. The hidden type may mention
the function's generic parameters, type, const and logical, and nothing
else that is open: not a named logical result of the function, not a
`using` key, not a parameter's `Some` binder unless it is passed on as a
generic parameter is. A hidden type may mention another function's opaque
result type, but not, directly or through the hidden types of other
functions, an opaque result type of the same function at any arguments:
`f` may call itself and hide `Num`, but may not hide a type that holds
its own result. This is checked once the bodies are typed, and reported at
the function.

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
(`gen.some.compile-time`). In a compile-time-only function the opaque type
is in scope only until the end of the block that contains the `let`, as a
destructured type is (`gen.any.scope`): no value, type or inferred type
that mentions it outlives the block, so values of two iterations never
meet.

## Identity

r[gen.some.identity]
Two opaque types are the same type exactly when one of these holds:

- both come from the result of the same run-time function at the same
  generic arguments, every one of them, type, const and logical, those of
  an enclosing implementation included, and are the same binder of the
  same `Some` at the same position in its result type;
- they are the same binder of the same `let` (`gen.some.let`).

A function is *compile-time only* when it is a `macro fn` (`macro.fn` of
RFC 0016, proposed) or its signature mentions a code type of RFC 0016;
every other function is *run-time*, whatever its body reaches. Each call
of a compile-time-only function in the code has an opaque type of its own
for its `Some` result, apart from every other, and that opaque type is in
scope only until the end of the block that contains the call, as a
`let`'s is in a compile-time-only function (`gen.some.let`): each
execution of the call may hide a different type, and no two executions'
values meet.

```
let mut a = evens(3);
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
opaque, wherever it runs. A run-time generic function called there at an
opaque type is evaluated at the hidden type of the value in hand; the scope
of `gen.some.let` keeps two such calls from mixing their results. A `Some` value placed in a template is the value
it hides (`macro.template.splice` of RFC 0016).

r[gen.some.core]
The core calculus has no `Some` type, and gets one declaration: an *opaque
type definition* `opaque f#i<P..>: B = H`, for binder `i` of the `Some`
results of function `f` with generic parameters `P`, bound `B` and hidden
type `H`. The core checks it once: `H` is well formed under `P`, mentions
nothing open but `P`, satisfies `B` (each trait of `B` has its
implementation at `H`), and mentions no opaque definition that mentions
`f#i` back. Inside `f`'s body `f#i<P..>` is `H`; everywhere else it is an
abstract type with bound `B`, checked as a type parameter with that bound
is. Erasure replaces it by `H` at the call's arguments, as it replaces a
type parameter, so nothing new is trusted. A parameter's `Some` is the type
parameter of `gen.some.param`; a `let`'s binder is the initializer's type,
checked against the bound where the `let` is.
