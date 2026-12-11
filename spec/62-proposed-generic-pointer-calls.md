# 62. Proposed: calls through function pointers at generic types (RFC 0062)

**Every rule in this chapter is proposed by
[RFC 0062](../design/rfcs/0062-generic-pointer-calls.md). None is accepted
and none is implemented.** If the RFC is accepted, `fn.pointer.generic`
moves to chapter 4 after `fn.pointer.call`, and `gen.any.fn-type` moves to
chapter 23 after `gen.any.fn-address`.

A function pointer is one code address with the native calling convention
of its signature ([fn.pointer](04-functions.md)). How a parameter or result
passed by value travels, in registers or through memory, depends on its
layout. Code compiled once for every argument of a parameter
([elab.dictionary](17-generic-declarations.md)), and a destructure, which
is always compiled once ([gen.any.compile](23-trait-values.md)), do not
know that layout when it depends on the parameter. A parameter with mode
`&` or `&mut` is passed as an address in every convention, whatever its
type.

## Calls

r[fn.pointer.generic]
The *call boundary* of a function pointer type is the set of type and
const parameters on which the layout of a parameter it takes by value, or
of its result, depends: those that the parameter or result type holds
inline in the sense of `gen.any.layout`, after each associated type whose
definition is known is replaced by it. Parameters with mode `&` or `&mut`
add nothing. A call through a function pointer, or through an `extern fn`
pointer, is rejected if its call boundary contains a parameter whose bound
does not include `Closed` or a type introduced by a destructure. The
parameters of a body include those of its enclosing implementation and
trait; the `Self` of a trait is not `Closed`, and neither is a trait
member's own type parameter ([gen.any.closed](23-trait-values.md)). The
built-in closure implementation of a function pointer type
(`fn.pointer.closure`) calls the pointer, so passing such a pointer where
a closure is expected is a call for this rule. A `Closed` parameter is
compiled once per argument in every build profile (`gen.any.compile`), so
the convention is known wherever such a call is accepted.

```
fn call<T: Closed>(f: fn() -> T) -> T { f() }        // accepted
fn call_open<T>(f: fn() -> T) -> T { f() }           // rejected: T is not Closed
fn each<T>(x: &T, f: fn(&T) -> u32) -> u32 { f(x) }  // accepted: by address
```

## Trait values

r[gen.any.fn-type]
A trait value's body holds no bound type name at a call boundary, after
each associated type that the bound fixes by an equality is replaced by its
definition. A function pointer type, `extern fn` type included, holds at a
call boundary its call boundary (`fn.pointer.generic`). A struct, enum or
union `S<A..>` holds at a call boundary what each of its arguments holds at
a call boundary, and every name held inline by an argument for a parameter
that a field type of the declaration `S` holds at a call boundary, computed
to a fixed point over the declarations. `Ptr<T>`, a tuple, an array and a
slice hold at a call boundary what their parts hold there; a trait value
type holds what its body holds; an associated type holds every name its
arguments mention. Logical fields, proofs and permissions never count. A
trait value type whose body does not meet this is rejected.

```
type Maker = Any<|S: Show| -> fn() -> S>;               // rejected
type Maybe = Any<|S: Show| -> Option<fn() -> S>>;       // rejected
struct Visit<T> { at: Ptr<T>, f: fn(&T) -> u32 }
type Visitor = Any<|S: Show| -> Visit<S>>;              // accepted: by address
```
