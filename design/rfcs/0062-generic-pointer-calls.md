# RFC 0062: Calls through function pointers at generic types

- **Status:** draft
- **Issue:** issues/generic-pointer-calls.md
- **Supersedes:** none

## Summary

A shared generic body (`elab.dictionary`) cannot call a function pointer
whose type mentions one of its type parameters. A function pointer is one
code address with the native calling convention of its signature, and that
convention depends on the parameter's layout. Today the chapter 13 pipeline
refuses `fn call<T>(f: fn() -> T) -> T { f() }` in development builds and
runs it in release builds. A trait value's destructure is always compiled
once (`gen.any.compile`, RFC 0053), so a body such as
`Any<|S: Show| -> fn() -> S>` could never be used at all.

The owner chose on 2026-12-11 (decision P1 of the issue):

1. **Development builds specialize** a generic declaration in each type
   parameter that reaches such a call, directly or through other generic
   code (`elab.pointer.specialize`). Function pointers keep the native
   convention.
2. **Trait values reject the case.** A body may not hold a hidden type in a
   function type (`gen.any.fn-type`), and code in a destructure may not call
   through such a pointer or use generic code that would need specializing
   at the opened type (`gen.any.fn-call`).

Accepting this RFC authorizes chapter 62's three rules and their examples.
It revises no accepted rule. `gen.any.fn-address`, which rejects taking an
address at an opened type, is unchanged and covers the other direction.
Nothing has been run for these rules yet. The gap was found by running
`proverb run --chapter13` on the trait values build branch
(`claude/trait-values-surface-build`), after function pointer types reached
the type checker (etwo4j d2618e22).

## Motivation

```
struct Num { n: u32 }
fn mk() -> Num { Num { n: 7 } }
fn call<T>(f: fn() -> T) -> T { f() }
fn main() -> u32 { call(mk).n }
```

`mk` returns a `Num` by value with the target's convention for an 8-byte
struct, in registers on x86-64. A body of `call` shared over all `T`
receives `T`'s size from its type record, but cannot choose at run time
between returning in registers and through a hidden result pointer. Every
backend fixes the convention at compile time. The release build is right,
because it specializes `call<Num>`. The development build has no code to
emit.

Trait values make the same problem permanent. A destructure is compiled
once and its hidden type is only known at run time:

```
type Maker = Any<|S: Show| -> fn() -> S>;
fn run(m: Maker) -> u32 {
    match m { Any::<S>(f) => f().show() }   // which convention?
}
```

## Design

### Development builds

`elab.pointer.specialize` defines when a type parameter *needs
specialization*:

- the body calls a pointer whose type, after normalizing associated types,
  mentions the parameter; or
- the body uses another declaration or implementation at an argument that
  mentions the parameter, and that one's matching parameter needs
  specialization. A use is a call, a function address, or the member table
  of an implementation the body selects.

The relation is a least fixed point over the bodies reached. A development
build compiles a declaration once per list of arguments for the parameters
that need specialization, and shares it in the rest, exactly as a `Closed`
parameter is specialized today (`gen.any.compile`). Release builds already
specialize everything, so they do not change. Meaning and ABI are the same
in both (`elab.specialize`).

The member-table case covers dictionaries. In `impl<U> Make for Vec<U>`, a
member that calls `fn() -> U` makes `U` need specialization. A shared body
that selects this implementation at `Vec<Y>`, where `Y` is its own
parameter, needs specialization in `Y`.

Outside a destructure, the relation changes only how code is compiled,
never what is accepted. Inside a destructure it decides acceptance
(`gen.any.fn-call`), so it is recorded as a dependency of each user on the
bodies reached. That matches the precedent of RFC 0058's
`types.layout.fits`, whose verdict may depend on a callee's body.

### Trait values

`gen.any.fn-type` rejects a body that holds a bound type name in a function
type. The relation follows `gen.any.layout`'s holds-inline relation: a
function pointer type holds what its parameters and result mention; a
struct, enum or union holds the arguments for parameters its fields hold in
a function type, as a fixed point; pointers, tuples, arrays and slices pass
through; an associated type holds all its arguments. So both
`Any<|S: Show| -> fn() -> S>` and `Any<|S: Show| -> Callback<S>>`, where
`Callback<T>` has a field `fn(&T) -> u32`, are rejected.
`Scaled<T> { at: Ptr<T>, scale: fn(u32) -> u32 }` is accepted.

`gen.any.fn-call` covers the pointers that arrive by other routes. A member
of the bound may return one (`fn maker() -> fn() -> Self`), and generic code
called at the opened type may contain one. Under a destructure, a call
through a pointer whose type mentions the opened type is rejected. So is a
use, at an argument mentioning that type, of a parameter that needs
specialization. The diagnostic names the call or the callee, and for a
callee it names the pointer call that made its parameter need
specialization.

## Rules

| Rule | Examples |
|---|---|
| `elab.pointer.specialize` | `litmus-packages/generic-pointer-calls/generic-pointer-call.accept.json`, `litmus-packages/generic-pointer-calls/transitive-pointer-call.accept.json`, `litmus-packages/generic-pointer-calls/shared-callee.accept.json`, `litmus-packages/generic-pointer-calls/specialized-callee.reject.json` |
| `gen.any.fn-type` | `litmus-packages/generic-pointer-calls/any-fn-unrelated.accept.json`, `litmus-packages/generic-pointer-calls/any-fn-result.reject.json`, `litmus-packages/generic-pointer-calls/any-fn-field.reject.json` |
| `gen.any.fn-call` | `litmus-packages/generic-pointer-calls/shared-callee.accept.json`, `litmus-packages/generic-pointer-calls/member-pointer-call.reject.json`, `litmus-packages/generic-pointer-calls/specialized-callee.reject.json` |

`elab.pointer.specialize` is a compilation rule. Its one rejected example
is rejected by `gen.any.fn-call`, which the rule feeds.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A trait value type with a hidden type in a function type is rejected (`gen.any.fn-type`). No signature changes; no new class. |
| Contracts, logic and proofs | None. Function pointers are not called in logic (`fn.pointer.limits`). |
| Ownership and permissions | None. |
| Erasure and runtime behavior | Development builds emit more specialized copies of generic code that calls pointers at its parameters. Function pointer calls keep the native convention, so a call through a table of callbacks is unchanged in cost. |
| Modules, compilation and caching | Whether a parameter needs specialization is a property of bodies. RFC 0056 (recorded dependencies) gains it as a dependency kind of users on the bodies reached. Compile time in development builds rises only for code that calls such pointers. |
| C interoperability | None. `extern fn` pointer types keep the C convention and are not affected. |
| Diagnostics | Two new rejections under trait values, each naming the pointer call or the callee and the call that caused it. |
| Trust model and Lean model | None in the trust model. The Lean erasure model specializes the same parameters as the compiler (differential test), and its checker of trait values gains both rejections. |

## Alternatives

- **One convention for every Proverb function pointer, all by address**
  (option P1 (b) of the issue). Every parameter and result is passed through
  memory, so shared bodies and destructures can call any pointer, and
  `Any<|S| -> fn() -> S>` works. Every pointer call pays a copy and loses
  register passing, which hurts callback tables in hot loops. Swift does
  this with reabstraction thunks, which a one-word pointer cannot carry.
- **Leave it unsupported** (P1 (c)). Development builds refuse programs
  release builds accept, which `elab.specialize`'s "common meaning" forbids.
- **A signature class instead of bodies** (P2 (b)). Requiring `T: Closed`
  on a parameter whose pointer calls mention it would make the property
  visible in signatures, with no body dependency. It costs users a bound
  that only reflects how code is compiled.
- **Only the body rule, no call rule** (P3). Members returning pointers at
  `Self` would still reach an uncompilable call inside a destructure.

## Prior art

Rust monomorphizes every generic function, so the question does not
arise; `dyn Trait` cannot expose a method returning `Self`. Swift's
generic code calls function values through a maximally abstracted
convention and inserts reabstraction thunks at conversions. Go's GC-shape
stenciling specializes per layout shape, which is close to specializing in
the parameters whose layout the code depends on.

## Unresolved questions

The issue records P1 (chosen), P2 and P3, each with a recommendation.
Implementation, after acceptance: compute the relation in elaboration over
reached bodies, with the Lean erasure model first; development-build
specialization in erasure; the two trait value rejections in the type
checker (fn types in bodies) and elaboration (calls in destructures);
the dependency kind in RFC 0056's store; then run the examples above as
source runs on C and Cranelift in both profiles.
