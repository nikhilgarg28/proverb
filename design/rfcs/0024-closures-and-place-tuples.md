# RFC 0024: Closures as generics, and tuples of places in the core

- **Status:** proposed
- **Issue:** issues/closures-and-place-tuples.md
- **Supersedes:** none

## Summary

The core loses its closure value. A closure written without `move` is
elaborated into things the core already has: a generic type argument, an
implementation of a trait generated for its closure type, and the places it
captures, lent to the call as two tuples of places, one by `&` and one by
`&mut`. A function that takes a closure becomes a generic function. A
`move` closure is already a struct with an implementation; this RFC adds
how one is passed where a closure type is expected.

The core's tuple of places `(p, ..)` gets a rule for the place form as an
argument or a hold, `core.check.place-tuple`, and a runtime representation,
`core.place-tuple.runtime`. Chapter 13 lists the form in
`core.syntax.places` and uses tuple places for accessor results, but no rule
says how `&(p, ..)` is checked. It is what lends the captures, and what the
source form `(&mut x, &mut y)` of `values.place.tuple` elaborates to.

Accepting this RFC authorizes the rules of
`spec/26-proposed-closures-and-place-tuples.md`, withdraws
`core.check.closure` and the closure rvalue of `core.syntax.statements`,
and revises `core.syntax.places`, two rows of `elab.table` and, by a
consequence, `fn.closure.forward`. Three things it makes precise that
chapter 4 leaves open: what a closure's body knows about what it captures
(`elab.closure.facts`, issue C2), what passing a `move` closure unmarked
does (`elab.closure.value`, issue C5), and that a function that wraps its
own closure and calls itself with it is rejected (issue C4), which narrows
what `fn.closure.forward` reads as allowing. Nothing here has run: the
examples are fixtures a compiler has not checked.

## Motivation

The owner asked for a core that is nearly complete, so that the rest of
the work is elaboration (2026-12-09), and preferred closures out of the
core as structs if that works. Chapter 13 today has

```
r ::= .. | |x: M T, ..; y: A, ..| s           a closure

r[core.check.closure]
A closure is checked as a function body in the context where it appears. It
may mention enclosing places; each one it mentions is treated as an
argument of the call the closure is passed to, with the mode of its use. A
closure value may only be an argument of a call or be called.
```

Reading 1 of `issues/core-relations-readings.md` (on PR #126) found that this gives a
closure no type, says nothing of how the callee is checked, and, read
literally, is unsound: a body "checked in the context where it appears"
assumes the facts known there, and a second call of a closure that changes
a capture finds those facts stale.

```
fn twice(f: ||) { f(); f(); }

fn fill(xs: &mut [u32; 1]) {
    let mut i = 0usize;
    twice(|| { xs[i] = 7u32; i = i + 1usize; });   // checked in context: i === 0, so xs[i] is in bounds
}                                                  // the second call writes xs[1]
```

The reading accepts this program, and its second call writes past the
array. A sound reading needs to say which facts the body may assume. And a
callee such as `twice` must be checked once, for every closure it may be
given, which the rule does not say how to do.

## Design

### What the user writes

Nothing changes in the source language.

```
fn apply(x: u32, f: |u32| -> u32) -> u32 { f(x) }

fn shift(x: u32, step: u32) -> u32
    needs(@(step < 1000))
{
    apply(x, |v| if v < 1000u32 { v + step } else { v })
}
```

### What elaboration makes of it

A closure type has a trait, one for each closure type
(`elab.closure.type`). Its name is the closure type itself, with free type,
const and logical variables made parameters of the trait:

```
trait Closure[|u32| -> u32] {
    type Shared;                     // the places the closure reads
    type Excl;                       // the places the closure changes
    type Ghost: Logical;             // logical values its facts mention
    logic fn holds(g: Ghost, s: Snap<Shared>) -> Prop;
    fn call(s: &Shared, x: &mut Excl, y: u32; g: Ghost, h: @(holds(g, s))) -> u32;
}
```

A permission or proof parameter of the closure type goes to `call`'s
`needs` block, and a logical generic parameter becomes one of `call`'s. A
function that takes a closure is generic over it (`elab.closure.param`),
and a call of the closure is a call of the trait member
(`elab.closure.call`):

```
fn apply<F: Closure[|u32| -> u32]>(x: u32, f.s: &F::Shared, f.x: &mut F::Excl;
                                   f.g: F::Ghost, f.h: @(F::holds(f.g, f.s))) -> u32 {
    F::call(&f.s, &mut f.x, x; f.g, f.h)
}
```

The closure itself is a struct with no fields, standing for the closure,
and an implementation whose `call` is its body (`elab.closure`):

```
struct shift#0 {}
logic fn shift#0::holds(g: (), s: (u32,)) -> Prop { s.0 < 1000 }
fn shift#0::call(s: &(u32,), x: &mut (), v: u32; g: (), h: @(s.0 < 1000)) -> u32 {
    if v < 1000u32 { v + s.0 } else { v }
}
impl Closure[|u32| -> u32] for shift#0 {
    type Shared = (u32,);            // step, read
    type Excl = ();                  // nothing changed
    type Ghost = ();
    holds = shift#0::holds;          // elab.closure.facts: what was known of step
    call = shift#0::call;
}
```

and the call passes the captures in place, as tuples of places:

```
apply<shift#0>(x, &(step,), &mut (); (), proof of step < 1000)
```

`shift#0` is generic over every type, const and logical variable its
captures, ghost and closure type mention, so a closure in
`fn map<T, const N: usize>(..)` that captures a `[T; N]` is `map#0<T, N>`.

The struct with no fields is the "struct of the closure" the owner asked
about. Its captures are not its fields: a capture of a closure written
without `move` is a borrow, and a field cannot hold a borrow
(`values.second-class.consequence`). Building a struct would also move or
copy what it captures. The tuple of places lends the captures where they
are, which is what `fn.closure` means by capturing.

### What is captured

`elab.closure.captures`: locals, parameters, names bound by a hold, and
field paths from them; an element of an array or slice captures the whole
array or slice, since the body evaluates its index at each call. Statics
are not captured. A read place that overlaps a changed one is captured as
the shorter path, changed. A permission of the logical context, such as
`Alive(k)` inside a `using`, is put into a fresh local for the call and
lent with the places, then taken back: the core's `put` and `take` already
do this, so no tuple of permissions is needed.

The captures are lent at the call, after the other arguments are evaluated,
so `apply(|v| v + step, bump(&mut step))` lends `step` after `bump` ran. A
closure bound by `let` holds its captures from the binding to the end of
the block, as an alias does (`elab.closure.local`).

### What the body knows

`elab.closure.facts`: the body assumes the facts known where the captures
are lent that mention the places it reads, together with the logical values
those facts mention, which the ghost carries. With
`needs(@(step < n), @(n <= 1000))` the ghost holds `n` and `holds` is
`s.0 < n && n <= 1000`. Those places are held by `&` until the callee
returns, and the ghost is immutable, so the facts stay true for every call.
A place the body changes is known only by its type: the call before may
have changed it. In the example of the motivation `xs[i]` is rejected
(P0312): nothing is known of `i` in the body. A program that needs an
invariant on a changed capture writes it in a type with a proof field,
until a later RFC lets a closure state one (issue C2).

### Passing a closure on, and closures that are values

A function passes its closure on with the same four arguments, and a
closure that mentions another closure captures its `s` and `x`
(`elab.closure.call`). A `move` closure is a struct that implements a
trait; where a closure type is expected it implements that trait too
(`elab.closure.value`). Passed unmarked it is moved into the call, as any
unmarked argument is, and dropped after it; `&g` and `&mut g` lend it. A
body that consumes a capture cannot be called more than once, so it is
rejected there (`fn.closure.no-consume`).

### Tuples of places

`core.check.place-tuple`: `&(p1, .., pn)` and `&mut (p1, .., pn)` are
arguments, or places of a `hold`, of type `(T1, .., Tn)` and content
`(t1, .., tn)`. Each part counts as an argument for the overlap checks, so
the call's `apart` list proves `&mut (v[i], v[j])` apart. A fresh content
`v` after the call gives each part `v.i`, in order. Every part has the
tuple's mode, and parts are not themselves tuples of places (issue C3). In
the source, `(&mut x, &mut y)` where one place of tuple type is expected
(`values.place.tuple`) elaborates to `&mut (x, y)`.

### Runtime meaning

`core.place-tuple.runtime`: a function such as
`order(t: &mut (u32, u32))` is compiled once and must accept both a real
tuple and `(&mut x, &mut y)`. So a place of tuple type held by `&` or
`&mut` is always one pointer per component, and its whole reads and writes
go component by component. Through a type parameter, the pointers go in an
array in the caller's frame. This costs a borrowed real tuple `n` pointers
in place of one; tuples in the source are small.

A generic function compiles by dictionaries or by specialization
(`elab.dict`); a closure parameter is no different. Under dictionaries, `f`
is a code pointer to `call` and two pointers to pointer arrays, the shape of
a C callback with an environment, without allocation. Under specialization,
`call` is inlined where it pays. `Ghost`, `holds` and the struct with no
fields erase.

## Rules

| Rule | Examples |
|---|---|
| `core.check.place-tuple` | `litmus/values-exclusive/place-tuple-argument.accept.prvb`, `litmus/values-exclusive/place-tuple-alias.accept.prvb`, `litmus/values-exclusive/place-tuple-elements-apart.accept.prvb`, `litmus/values-exclusive/place-tuple-overlap.reject.prvb`, `litmus/values-exclusive/place-tuple-mixed-modes.reject.prvb` |
| `core.place-tuple.runtime` | `litmus/values-exclusive/place-tuple-argument.accept.prvb` |
| `core.decls.closure-trait` | `litmus/fn-closure/closure-type-trait-shared.accept.prvb` |
| `elab.closure.type` | `litmus/fn-closure/closure-type-trait-shared.accept.prvb` |
| `elab.closure.param` | `litmus/fn-closure/shared-capture-fact.accept.prvb`, `litmus/fn-closure/closure-forwarded.accept.prvb` |
| `elab.closure.call` | `litmus/fn-closure/closure-forwarded.accept.prvb` |
| `elab.closure.captures` | `litmus/fn-closure/closure-captures-permission.accept.prvb` |
| `elab.closure` | `litmus/fn-closure/shared-capture-fact.accept.prvb`, `litmus/fn-closure/exclusive-capture-fact.reject.prvb` |
| `elab.closure.local` | `litmus/fn-closure/closure-bound-by-let.accept.prvb` |
| `elab.closure.facts` | `litmus/fn-closure/shared-capture-fact.accept.prvb`, `litmus/fn-closure/exclusive-capture-fact.reject.prvb` |
| `elab.closure.value` | `litmus/fn-closure/move-closure-as-closure-type.accept.prvb`, `litmus/fn-closure/move-closure-consumes-as-closure-type.reject.prvb` |
| `gen.recursion` | `litmus/gen-recursion/closure-wraps-itself.reject.prvb` |

`core.place-tuple.runtime`, `core.decls.closure-trait`, `elab.closure.type`,
`elab.closure.param`, `elab.closure.call`, `elab.closure.captures` and
`elab.closure.local` have no rejection example of their own: they say how
accepted programs are translated and represented, and what they reject is
rejected by the source rules of chapter 4. `core.decls.closure-trait` is
about separate packages; its fixture is one package, and a package case is
added when package fixtures can carry closures. `gen.recursion` gains only
a rejection: its acceptances are RFC 0007's.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A function or trait member with a closure parameter is generic in the core. Its source signature is unchanged; its interface records the closure type, from which the trait follows. Its address cannot be taken (`fn.pointer.from`), as for any function with an open type parameter |
| Contracts, logic and proofs | `holds` is a generated logic fn; the caller proves it where the captures are lent, from facts it already has. A closure type still carries no contract (`fn.closure.type`). A closure cannot assign a kept binding of its enclosing function |
| Ownership and permissions | The captures are lent for the callee's call, as arguments are; a closure without `move` still does not escape, since a borrow cannot be stored. `fn.closure.no-consume` follows from `x` being `&mut`: it must be whole when `call` returns. Permissions of the context are lent through a local with `put` and `take` |
| Erasure and runtime behavior | No closure value exists at run time. A borrowed tuple is one pointer per component (`core.place-tuple.runtime`). `Ghost`, `holds` and the struct with no fields erase |
| Modules, compilation and caching | The trait of a closure type is generated in each package that mentions the type; the core checks that all copies are equal (`core.decls.closure-trait`). The struct of a closure is private to its function |
| C interoperability | None. An `extern fn` is not a closure type |
| Diagnostics | Errors are reported against the source closure. A failure to prove `holds` cannot happen: it is a conjunction of facts already known there |
| Trust model and Lean model | The core loses a form; the model never had it (reading 1). Trait member calls with associated types and logic fns (`core.check.trait`), which the model does not yet implement, become required for closures; they are built next. Tuples of places are added to the model with this rule |

A function that passes a new closure wrapping its own closure parameter to
itself instantiates itself at a new struct type at each level. That is a
type-growing instantiation cycle, which `gen.recursion` (RFC 0007) rejects
in both development and release checking, so such a function is rejected
(issue C4). Passing the closure on unchanged is not affected.

A trait value (RFC 0012, not merged) whose trait has a member with a
closure parameter would have a generic member, which a trait value cannot
dispatch; RFC 0012's object rules decide that.

## Alternatives

- **Keep the closure form in the core and specify it.** One rvalue, a rule
  for checking it in context, a rule for the callee, and a reading of facts.
  The callee would still have to be checked once for every closure, which
  is what a type parameter does. Two mechanisms for one job.
- **A closure as a code pointer and an environment pointer.** No generated
  trait, but the environment pointer has a type the callee cannot know, so
  the core would need an existential or an untyped pointer with trusted
  casts. An existential is what the trait values of RFC 0012 (PR #104) and
  RFC 0022 (PR #125), neither merged, would add, with their own open
  questions.
- **A `std` trait family in place of a generated trait per closure type.**
  `trait FnMut<Args> { type Out; fn call(&mut self, args: Args) -> Out; }`
  cannot say a parameter's mode (`|&B| -> R`), a logical generic parameter
  (`fn.closure.generic`) or a result that depends on a parameter
  (`fn.closure.result`). A generated trait states them as written.
- **One environment place with per-component modes.** A single parameter
  of type `(&A, &mut B)` instead of `s` and `x`. It needs a mixed-mode
  parameter in the core, which chapter 13 admits only for accessor results.
  Two parameters use what exists.
- **The body knows nothing of its captures but their types.** Simpler than
  `holds` (issue C2, option a). It rejects the motivating `shift`, whose
  closure needs `step < 1000`.

## Prior art

Rust gives each closure a unique type that implements `Fn`, `FnMut` or
`FnOnce`, with captures as fields of references; generics over the trait
are monomorphized. We follow the unique type and the trait, but cannot hold
references in fields, so the captures are lent beside it. Defunctionalization
(Reynolds 1972) names each closure by a constructor; our struct with no
fields is that constructor. Verifiers that check closures against
specifications (Prusti's closure specifications, Creusot's `FnMut` with
pre- and postconditions) put contracts on closure types; ours carries no
contract (`fn.closure.type`), and `holds` is computed instead of written.

## Unresolved questions

Every question is in
[issues/closures-and-place-tuples.md](../../issues/closures-and-place-tuples.md):
C1 the representation, C2 what a body knows, C3 where tuples of places may
stand, C4 the rejection of a function that wraps its own closure and calls
itself with it, and C5 what passing a `move` closure unmarked does. Each
lists what it blocks and a recommendation.

Implementation, once accepted: the model and the Rust checker gain tuples
of places and trait member calls (with associated types and logic fns),
with litmus-chapter13 programs for each; elaboration then emits the
generated trait, struct, implementation and call, after the elaboration
stage that emits chapter 13 core. None of the examples here has run.
