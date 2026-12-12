# RFC 0062: Calls through function pointers at generic types

- **Status:** accepted
- **Issue:** issues/generic-pointer-calls.md
- **Supersedes:** none

## Summary

A shared generic body (`elab.dictionary`) cannot call a function pointer
when the layout of something the call passes by value depends on one of the
body's type parameters. A function pointer is one code address with the
native calling convention of its signature, and the convention depends on
that layout. Today the chapter 13 pipeline refuses
`fn call<T>(f: fn() -> T) -> T { f() }` in development builds and runs it
in release builds. A trait value's destructure is always compiled once
(`gen.any.compile`, RFC 0053), so a body such as
`Any<|S: Show| -> fn() -> S>` could never be used.

The owner chose on 2026-12-11 (decision P1 of the issue) that such code be
specialized in development builds, and that trait values reject the case.
This draft writes out the recommended way of saying which code that is
(decision P2, chosen 2026-12-12): the parameter is declared `Closed`. A `Closed`
parameter is already compiled once per argument in every profile, and is
already never an opened type (`gen.any.compile`, `gen.any.closed`):

- **`fn.pointer.generic`**: a call through a function pointer is rejected
  when its *call boundary* contains a parameter that is not `Closed`, or an
  opened type. The call boundary is the set of parameters on which the
  layout of a by-value parameter or the result depends; a `&` or `&mut`
  parameter adds nothing (decision P3, chosen 2026-12-12).
- **`gen.any.fn-type`**: a trait value body may not hold a hidden type at a
  call boundary.

Accepting this RFC authorized two rules and their examples: `fn.pointer.generic`
in [chapter 4](../../spec/04-functions.md) and `gen.any.fn-type` in
[chapter 23](../../spec/23-trait-values.md). The owner accepted it on
2026-12-12; both were applied with the acceptance. It revises no accepted rule: checking stays signature-only (`mod.check`,
`gen.compile`). `gen.any.fn-address`, which rejects taking an address at an
opened type, is unchanged and covers the other direction. Nothing has been
run for these rules. The gap was found by running `proverb run --chapter13`
on the trait values build branch (`claude/trait-values-surface-build`) after
function pointer types reached the type checker.

The examples use RFC 0057's surface syntax, which is accepted but not on
this branch.

## Motivation

```
struct Num { n: u32 }
fn mk() -> Num { Num { n: 7 } }
fn call<T>(f: fn() -> T) -> T { f() }
fn main() -> u32 { call(mk).n }
```

`mk` returns a 4-byte struct by value with the target's convention. A body
of `call` shared over all `T` receives `T`'s size from its type record, but
cannot choose at run time between returning in a register and returning
through a hidden result address. Every backend fixes the convention at
compile time. The release build is right because it specializes
`call<Num>`. The development build has no code to emit.

Trait values make the same problem permanent, because the hidden type is
only known at run time:

```
type Maker = Any<|S: Show| -> fn() -> S>;
fn run(m: Maker) -> u32 {
    match m { Any::<S>(f) => f().show() }   // which convention?
}
```

## Design

### Which calls

The call boundary of `fn(P1, .., Pn) -> R` is every type or const parameter
that a by-value `Pi`, or `R`, holds inline in the sense of `gen.any.layout`,
after known associated types are replaced. Holding inline is the relation
that decides layout, so a parameter outside the call boundary cannot change
the convention:

| Pointer type in `fn f<T>` | Call boundary |
|---|---|
| `fn() -> T` | `T` |
| `fn(&T) -> u32`, `fn(&mut T)` | none |
| `fn(Ptr<T>) -> u32` | none |
| `fn([T; 2])`, `fn((T, u8))` | `T` |
| `fn() -> [u8; N]` | `N` |
| `fn(Vec<T>)`, where `Vec` holds `T` behind a pointer | none |

This fixes `&` and `&mut` parameters as passed by address in every
convention, which the compiler already does.

### Closed

A call whose call boundary holds a parameter must have that parameter
bounded by `Closed`:

```
fn call<T: Closed>(f: fn() -> T) -> T { f() }
fn twice<T: Closed>(f: fn() -> T) -> (T, T) { (call(f), call(f)) }
```

`gen.any.compile` already compiles a declaration once per argument list
for its `Closed` parameters, in every profile, so development builds
specialize exactly this code, which is the owner's P1 choice. Callers are
checked by signature: `gen.any.closed` already rejects a non-`Closed`
parameter or an opened type as the argument of a `Closed` parameter. So
`twice` must say `Closed` too, and `call::<S>(..)` inside a destructure is
rejected with no new rule. The property is visible in signatures, and a
body edit never changes whether a caller compiles.

Two consequences follow from existing rules:

- A trait member's own type parameter cannot be `Closed` (RFC 0053), since
  a member reached through a table has one compiled body. So a member body
  cannot call `fn() -> X` at its own `X`. A free function, called with a
  concrete type, can.
- The `Self` of a trait is not `Closed`, so a default body cannot call a
  pointer at `Self`; an implementation, where `Self` is its type, can.

The built-in closure implementation of a function pointer type
(`fn.pointer.closure`) calls the pointer, so passing `f: fn() -> T` where a
`move` closure is expected counts as a call. `extern fn` pointers follow the
same rule, since the C convention also depends on layout.

### Trait values

Under a destructure, `fn.pointer.generic` rejects any call whose call
boundary contains the opened type, wherever the pointer came from: from the
payload, or from a member such as `fn maker() -> fn() -> Self`.
`gen.any.fn-type` also rejects the body type itself, as the owner chose, so
the error comes at the type and not at a later call. Its relation is
transitive through generic types, so `Option<fn() -> S>` and a struct with
a field `fn() -> T` at `S` are rejected. `fn(&S) -> u32`, behind a struct
holding `Ptr<S>`, is accepted and can be called in the destructure.

### Diagnostics

A rejected call names the parameter whose layout decides the convention and
suggests bounding it by `Closed`. When that is impossible (an opened type,
a member's own parameter, `Self` in a default body), it says why and
suggests taking the value by `&` instead. A rejected trait value type names
the field path that reaches the function type.

## Rules

| Rule | Examples |
|---|---|
| `fn.pointer.generic` | `litmus-packages/generic-pointer-calls/closed-result.accept.json`, `litmus-packages/generic-pointer-calls/by-address.accept.json`, `litmus-packages/generic-pointer-calls/transitive-closed.accept.json`, `litmus-packages/generic-pointer-calls/any-fn-by-address.accept.json`, `litmus-packages/generic-pointer-calls/any-fn-unrelated.accept.json`, `litmus-packages/generic-pointer-calls/open-result.reject.json`, `litmus-packages/generic-pointer-calls/member-own-parameter.reject.json`, `litmus-packages/generic-pointer-calls/member-pointer-in-destructure.reject.json` |
| `gen.any.fn-type` | `litmus-packages/generic-pointer-calls/any-fn-by-address.accept.json`, `litmus-packages/generic-pointer-calls/any-fn-unrelated.accept.json`, `litmus-packages/generic-pointer-calls/any-fn-result.reject.json`, `litmus-packages/generic-pointer-calls/any-fn-in-option.reject.json`, `litmus-packages/generic-pointer-calls/any-fn-field.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Generic code that calls a pointer passing its parameter by value bounds the parameter by `Closed`, and so do its generic callers. A trait value type holding a hidden type at a call boundary is rejected. |
| Contracts, logic and proofs | None. Function pointers are not called in logic (`fn.pointer.limits`). |
| Ownership and permissions | None. |
| Erasure and runtime behavior | No new mechanism: `Closed` parameters are already specialized in every profile. Function pointer calls keep the native convention, so callback tables keep their cost. `&` and `&mut` parameters are fixed as passed by address. |
| Modules, compilation and caching | Checking stays signature-only. Development builds compile one copy per `Closed` argument list, only for code that declares it. |
| C interoperability | `extern fn` pointer calls follow the same rule. |
| Diagnostics | Rejections name the parameter or the field path and suggest `Closed` or `&`. |
| Trust model and Lean model | None in the trust model. The Lean checker gains both rejections, with a differential test against the compiler. |
| Const parameters (RFC 0058, proposed) | A const parameter in a call boundary must be `Closed` too, because a shared body takes it as a run-time value and cannot pick a convention from it. |

## Alternatives

- **Infer the parameters from bodies** (P2 (b)). There are no annotations,
  but whether a destructure compiles would then depend on callee bodies.
  That revises `mod.check` and `gen.compile` (signature-only checking), and
  makes a body edit upstream able to break code downstream. It also leaves
  trait members with their own type parameters unsolved, because a call
  through a table cannot be specialized.
- **Count every mention, not only by-value positions** (P3 (b)). That is
  simpler to state, but it needlessly rejects `fn(&T)` callbacks such as
  `for_each`.
- **One by-address convention for every function pointer** (P1 (b)) and
  **leaving it unsupported** (P1 (c)) were not chosen; see the issue.

## Prior art

Rust monomorphizes every generic function, so the question does not
arise, and `dyn Trait` cannot expose a method returning `Self` by value.
Swift calls function values from generic code through a maximally
abstracted convention and inserts reabstraction thunks, which a one-word
pointer cannot carry. Go's GC-shape stenciling specializes per layout
shape, which is close to specializing in the parameters a layout depends
on.

## Unresolved questions

Decisions P1, P2 and P3 are chosen. A fresh review was answered; the text after its fixes has not been reviewed again.
The specialization is finite for the reason `Closed` specialization
already is: `gen.recursion` rejects type-growing cycles, and
`gen.any.closed` keeps opened types out of `Closed` arguments.
Implementation, after acceptance:

1. Compute the call boundary from the layout relation the type checker
   already has (`finite::trait_values`).
2. Check calls in the type checker, then add the trait value body check.
3. Make development builds specialize `Closed` parameters of plain generic
   functions, where they do not already.
4. Mirror both rules in the Lean checker.
5. Run the accept examples as source runs on C and Cranelift, in dev and
   release.

The accept examples test nothing until then.
