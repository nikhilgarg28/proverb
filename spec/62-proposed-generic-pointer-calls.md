# 62. Proposed: calls through function pointers at generic types (RFC 0062)

**Every rule in this chapter is proposed by
[RFC 0062](../design/rfcs/0062-generic-pointer-calls.md). None is accepted
and none is implemented.** If the RFC is accepted, `elab.pointer.specialize`
moves to chapter 17 after `elab.dictionary`, and `gen.any.fn-type` and
`gen.any.fn-call` move to chapter 23 after `gen.any.fn-address`.

A function pointer is one code address with the native calling convention
of its signature ([fn.pointer](04-functions.md)). Code compiled once for
every argument of a type parameter, a shared body
([elab.dictionary](17-generic-declarations.md)), does not know that
convention when the signature mentions the parameter: how `fn() -> T`
returns its result depends on `T`'s size and layout. These rules say when
such code is compiled per argument instead, and what a trait value, whose
destructure is always compiled once ([gen.any.compile](23-trait-values.md)),
may not do.

## Development builds

r[elab.pointer.specialize]
A type parameter of a generic declaration or implementation *needs
specialization* when its body calls a function pointer whose type, with
associated types normalized, mentions the parameter, or when its body
uses another declaration or implementation at an argument that mentions
the parameter, for a parameter of that one that needs specialization. A
use is a call, a function address, or the member table of an
implementation that the body selects. The relation is the least fixed
point over the bodies reached. Development builds compile such a
declaration once for each list of arguments of its parameters that need
specialization, as release builds do ([elab.specialize](17-generic-declarations.md)),
and share it in its other parameters ([elab.dictionary](17-generic-declarations.md)).
Which parameters need specialization depends on bodies, so it is recorded
as a dependency of each user on the bodies reached. It changes no
program's meaning, and no program outside a destructure is accepted or
rejected because of it.

```
fn call<T>(f: fn() -> T) -> T { f() }   // T needs specialization
fn twice<T>(f: fn() -> T) -> (T, T) { (call(f), call(f)) }   // so does T here
```

## Trait values

r[gen.any.fn-type]
A trait value's body holds no bound type name in a function type. A
function pointer type holds in a function type every type name its
parameter and result types mention. A struct, enum or union `S<A..>`
holds in a function type every name that the arguments for the parameters
which the declaration `S`'s fields hold in a function type mention,
computed to a fixed point over the declarations. `Ptr<T>`, a tuple, an
array and a slice hold in a function type what their parts hold; a trait
value type holds what its body holds; an associated type holds every name
its arguments mention. Logical fields, proofs and permissions never count.
A trait value type whose body does not meet this is rejected.

```
type Maker = Any<|S: Show| -> fn() -> S>;           // rejected
struct Callback<T> { at: Ptr<T>, f: fn(&T) -> u32 }
type Calls = Any<|S: Show| -> Callback<S>>;         // rejected
struct Scaled<T> { at: Ptr<T>, scale: fn(u32) -> u32 }
type AnyScaled = Any<|S: Show| -> Scaled<S>>;       // accepted
```

r[gen.any.fn-call]
In the scope of a destructure, a call through a function pointer whose
type mentions a type the destructure introduced is rejected. So is a use,
in the sense of `elab.pointer.specialize`, of a declaration or
implementation at an argument that mentions such a type for a parameter
that needs specialization. The destructure is compiled once, so the code
it would need does not exist.

```
match v {
    Any::<S>(_t) => {
        let f = S::maker();   // fn() -> S, from a member
        f().size()            // rejected: a call through fn() -> S
    }
}
match v {
    Any::<S>(_t) => build<S>(),   // rejected if build's T needs specialization
}
```
