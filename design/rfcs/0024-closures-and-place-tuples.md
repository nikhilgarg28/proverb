# RFC 0024: Closures as generics, and tuples of places in the core

- **Status:** draft
- **Issue:** issues/closures-and-place-tuples.md
- **Supersedes:** none

## Summary

The core loses its closure value. A closure written without `move` is
elaborated into things the core already has: a generic type argument, an
implementation of a trait generated for its closure type, and the places it
captures, lent to the call as two tuples of places, one by `&` and one by
`&mut`. A function that takes a closure becomes a generic function. A
`move` closure is already a struct with an implementation; this RFC adds
only how one is passed where a closure type is expected.

The tuple of places `(p, ..)`, which `core.syntax.places` lists with no
rule that uses it, gets one: `core.check.place-tuple`. It is what lends the
captures, and it is what the source form `(&mut x, &mut y)` of
`values.place.tuple` elaborates to.

Accepting this RFC authorizes the rules of
`spec/26-proposed-closures-and-place-tuples.md`, withdraws
`core.check.closure` and the closure rvalue of `core.syntax.statements`,
and revises `core.syntax.places` and two rows of `elab.table`. It changes no
source rule: what a closure may do is still chapter 4's `fn.closure` rules.
It does make precise one thing chapter 4 leaves open, what a closure's body
knows about what it captures (`elab.closure.facts`, issue C2). Nothing here
has run: the examples are fixtures a compiler has not checked.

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

Reading 1 of `issues/core-relations-readings.md` found that this gives a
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
(`elab.closure.type`):

```
trait Closure[|u32| -> u32] {
    type Shared;                     // the places the closure reads
    type Excl;                       // the places the closure changes
    type Ghost: Logical;             // logical values its body mentions
    logic fn holds(g: Ghost, s: Shared) -> Prop;
    fn call(s: &Shared, x: &mut Excl, y: u32; g: Ghost, h: holds(g, s)) -> u32;
}
```

A function that takes a closure is generic over it (`elab.closure.param`),
and a call of the closure is a call of the trait member
(`elab.closure.call`):

```
fn apply<F: Closure[|u32| -> u32]>(x: u32, f.s: &F::Shared, f.x: &mut F::Excl;
                                   f.g: F::Ghost, f.h: F::holds(f.g, f.s)) -> u32 {
    F::call(&f.s, &mut f.x, x; f.g, f.h)
}
```

The closure itself is a struct with no fields, standing for the closure,
and an implementation whose `call` is its body (`elab.closure`):

```
struct shift#0 {}
impl Closure[|u32| -> u32] for shift#0 {
    type Shared = (u32,);            // step, read
    type Excl = ();                  // nothing changed
    type Ghost = ();
    holds = |g, s| s.0 < 1000;       // elab.closure.facts: what was known of step
    call = shift#0::call;
}
fn shift#0::call(s: &(u32,), x: &mut (), v: u32; g: (), h: s.0 < 1000) -> u32 {
    if v < 1000u32 { v + s.0 } else { v }
}
```

and the call passes the captures in place, as tuples of places:

```
apply<shift#0>(x, &(step), &mut (); (), proof of step < 1000)
```

The struct with no fields is the "struct of the closure" the owner asked
about. Its captures are not its fields: a capture of a closure written
without `move` is a borrow, and a field cannot hold a borrow
(`values.second-class.consequence`). Building a struct would also move or
copy what it captures. The tuple of places lends the captures where they
are, which is what `fn.closure` means by capturing.

### What the body knows

`elab.closure.facts`: the body assumes the facts known where the closure is
written that mention only the places it reads (and constants and logical
values it mentions). Those places are held by `&` from the closure's
creation until the callee returns, so the facts stay true for every call.
A place the body changes is known only by its type: the call before may
have changed it. In the example of the motivation `xs[i]` is rejected
(P0312): nothing is known of `i` in the body. A program that needs an invariant on a changed
capture writes it in the type, with a field that carries the proof, until
a later RFC lets a closure state an invariant (issue C2).

### Passing a closure on, and closures that are values

A function passes its closure on with the same four arguments (`fn.closure.forward`
already allows it). A closure that mentions another closure captures its
`s` and `x`. A `move` closure is a struct that implements a trait; passed
where a closure type is expected, it is lent whole, as `Shared` when its
body only reads its captures and as `Excl` otherwise (`elab.closure.value`).

### Tuples of places

`core.check.place-tuple`: `&(p1, .., pn)` and `&mut (p1, .., pn)` are
arguments, or places of a `hold`, of type `(T1, .., Tn)` and content
`(t1, .., tn)`. For `&mut` the parts are pairwise apart. A fresh content
`v` after the call gives each part `v.i`. The parts are not moved: a
parameter of tuple type is reached part by part where each part lives.
Mixed modes are not admitted in an argument; a tuple of accessor results
keeps its per-component modes as chapter 13 already says. In the source,
`(&mut x, &mut y)` where one place of tuple type is expected
(`values.place.tuple`) elaborates to `&mut (x, y)`.

### Runtime meaning

A generic function compiles by dictionaries or by specialization
(`elab.dict`); a closure parameter is no different. Under dictionaries,
`f` is a code pointer to `call` and two data pointers, the shape of a C
callback with an environment, without allocation. Under specialization,
`call` is inlined where it pays. A tuple of places at run time is a pointer
to each part, or, where the parts are adjacent in order, one pointer.

## Rules

| Rule | Examples |
|---|---|
| `core.check.place-tuple` | `litmus/values-exclusive/place-tuple-argument.accept.prvb`, `litmus/values-exclusive/place-tuple-overlap.reject.prvb`, `litmus/values-exclusive/place-tuple-mixed-modes.reject.prvb` |
| `core.decls.closure-trait` | `litmus/fn-closure/closure-type-trait-shared.accept.prvb` |
| `elab.closure.type` | `litmus/fn-closure/closure-type-trait-shared.accept.prvb` |
| `elab.closure.param` | `litmus/fn-closure/shared-capture-fact.accept.prvb`, `litmus/fn-closure/closure-forwarded.accept.prvb` |
| `elab.closure.call` | `litmus/fn-closure/closure-forwarded.accept.prvb` |
| `elab.closure` | `litmus/fn-closure/shared-capture-fact.accept.prvb`, `litmus/fn-closure/exclusive-capture-fact.reject.prvb` |
| `elab.closure.facts` | `litmus/fn-closure/shared-capture-fact.accept.prvb`, `litmus/fn-closure/exclusive-capture-fact.reject.prvb` |
| `elab.closure.value` | `litmus/fn-closure/move-closure-as-closure-type.accept.prvb` |
| `gen.recursion` | `litmus/gen-recursion/closure-wraps-itself.reject.prvb` |

`core.decls.closure-trait`, `elab.closure.type`, `elab.closure.param`,
`elab.closure.call` and `elab.closure.value` have no rejection example:
they say how accepted programs are translated, and what they reject is
rejected by the source rules of chapter 4.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A function with a closure parameter is generic in the core. Its source signature is unchanged; its interface records the closure type, from which the trait follows |
| Contracts, logic and proofs | `holds` is a generated logic fn; the caller proves it where the closure is written, from facts it already has. A closure type still carries no contract (`fn.closure.type`) |
| Ownership and permissions | The captures are lent for the callee's call, as arguments are; a closure without `move` still does not escape, since a borrow cannot be stored. `fn.closure.no-consume` follows from `x` being `&mut`: it must be whole when `call` returns |
| Erasure and runtime behavior | No closure value exists at run time; a dictionary is a code pointer and two data pointers. `Ghost` and `holds` erase |
| Modules, compilation and caching | The trait of a closure type is generated in each package that mentions the type, and all copies are one (`core.decls.closure-trait`). The struct of a closure is private to its function |
| C interoperability | None. An `extern fn` is not a closure type |
| Diagnostics | Errors are reported against the source closure. A failure to prove `holds` cannot happen: it is a conjunction of facts already known there |
| Trust model and Lean model | The core loses a form; the model never had it (reading 1). Trait member calls (`core.check.trait`), which the model does not yet implement, become required for closures; they are built next. Tuples of places are added to the model with this rule |

A function that passes a new closure wrapping its own closure parameter to
itself instantiates itself at a new struct type at each level. That is a
type-growing instantiation cycle, which `gen.recursion` (RFC 0007) rejects
in both development and release checking, so such a function is rejected
(issue C4). Passing the closure on unchanged is not affected.

## Alternatives

- **Keep the closure form in the core and specify it.** One rvalue, a rule
  for checking it in context, a rule for the callee, and a reading of facts.
  The callee would still have to be checked once for every closure, which
  is what a type parameter does. Two mechanisms for one job.
- **A closure as a code pointer and an environment pointer.** No generated
  trait, but the environment pointer has a type the callee cannot know, so
  the core would need an existential or an untyped pointer with trusted
  casts. An existential is what RFC 0012's trait values are, with their
  own open questions (RFC 0022).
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
stand, and C4 the rejection of a function that wraps its own closure and
calls itself with it. Each lists what it
blocks and a recommendation.

Implementation, once accepted: the model and the Rust checker gain
tuples of places and trait member calls (with associated types and logic
fns), with litmus-chapter13 programs for each; elaboration then emits the
generated trait, struct, implementation and call, after the elaboration
stage that emits chapter 13 core. None of the examples here has run.
