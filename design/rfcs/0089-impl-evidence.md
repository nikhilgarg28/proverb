# RFC 0089: Elaboration names the implementation evidence; Core only checks it

- **Status:** accepted
- **Issue:** issues/impl-evidence.md
- **Supersedes:** none

## Summary

Core today selects trait implementations itself. Whenever it needs a
trait to hold at a type (a call's bounds, an implementation's
supertraits, a trait value's binder bounds, a bounded struct, an
associated type at a concrete receiver, a dictionary), it searches the
program's implementations, matching their heads against the type. That
is resolution, and it runs in the checker, which the owner decided on
2026-12-09 only checks what elaboration hands it.

This RFC moves that search out of Core. Elaboration writes, for every
trait requirement Core checks, the *evidence* that meets it: which
implementation, at which type and index arguments, with the evidence of
that implementation's own bounds; or which bound in scope. Core checks each piece of evidence by substitution and
equality only. It never matches an implementation head against a type,
and the functions that do so leave the checker.

The type checker already finds this evidence to type the program, and
records part of it (`ImplRef` in the typed tree: `Callee.impls`,
`ImplDecl.where_impls`). Elaboration lowers that record, and computes
what it lacks, instead of dropping it.

The RFC also carries a small change to RFC 0044's sizes, which the owner
chose on 2026-12-19 15:38Z: a logical type in an implementation head
counts as one name plus the type parameters its term names.

Accepting it authorizes: a Core syntax change (evidence on calls, trait
value constructions, bounded type instances, implementations and
projections at concrete receivers; substitutions that carry evidence;
and a name on each implementation); the checker rule
`core.check.evidence` and revisions of `core.check.trait`,
`core.check.call`, `core.check.instance`, `core.check.impl`,
`core.ty.assoc` and `core.any.construct`; the elaboration rule
`elab.evidence`; and removing implementation search from Core's
checker, from erasure and from the Lean model's checker and evaluator.
Nothing here has run yet beyond a probe of the problem (below).

## Motivation

A generic logical type with derived relations:

```proverb
use std::logical::{PartialEquiv, Equiv};
#[derive(Logical, PartialEquiv, Equiv)]
pub enum LG<T> { A(T), B }
```

The derive writes `impl<T: Equiv> Equiv for LG<T>`, whose supertrait
`PartialEquiv` must hold for `LG<T>`. Core gets the implementation's
type as a logical term, `LG T::model`, and looks for an implementation
of `PartialEquiv` whose head matches it. Its matcher fills parameters
only inside named types, pointers, tuples and function types; a logical
type matches only when equal. The head is equal, but `T` is left
without a value, so the bound `T: PartialEquiv` of the candidate cannot
be checked and the program fails inside the compiler (P0907,
`core.check.trait`), on `main` and on the RFC 0084 build. A probe that
taught the matcher to fill parameters inside logical terms made it pass,
but only by adding more inference to Core, and only for parameters
written as variables: a run-time `T` seen through its model cannot be
read back, since two types may share a model.

The type checker had already found the answer when it checked the
program: `PartialEquiv for LG<T>` is met by the derived implementation at
`[T]`, whose bound `T: PartialEquiv` is met by the bound `T: Equiv`
through its supertrait. If elaboration writes that down, Core checks it
by substituting `T` for `T` in the named implementation's head and
comparing, with no matching at all. The same holds for every other place
Core searches today.

## Design

### Evidence

Evidence that `X: I<B..; t..>` holds is one of:

```
e ::= impl m <T..; u..> (e..)     an implementation by name
    | bound a I <B..; t..> via p   a bound in scope, through supertraits
```

- `impl m <T..; u..> (e..)`: the implementation named `m`, its type
  parameters at `T..`, all its logical indices at `u..`, and `e..` the
  evidence of its requirements: first each bound of each of its type
  parameters in declaration order, then each of its `where` bounds on
  other types in order.
- `bound a I <B..; t..> via p`: a bound `a: J<..>` that the declaration
  in scope gives its type parameter `a` (or an associated type of one),
  and the path `p` of supertraits from `J` to `I`, empty when `J` is `I`.

Implementations get names. Elaboration names each by its source path,
unique in the program, and Core rejects two implementations of one name
(G5).

Requirements the type checker meets by a class the compiler provides
(`ImplRef::Builtin`: a tuple's classes, a tuple scope, a closure type's
trait) carry no evidence. Those that are Copy or Discard are checked by
Core's class rules, as today; the others are refused by elaboration, as
they are today (G7).

### Canonical evidence

A requirement on a type parameter, or on an associated type of one, is
met only by `bound` evidence: `impl` evidence is rejected there, even
for a blanket implementation that would apply (a derived trait's, for
example). And the dictionary of `bound a I .. via p` is `a`'s one
dictionary variable for `I`, as today, whatever the path: the path is
checked, not used. With the overlap test of `core.check.impl`, which
stays, this makes evidence canonical: every requirement has at most one
dictionary, whichever evidence elaboration wrote, so no proof depends on
the choice (G6).

### Substitution carries evidence

Core substitutes types for type parameters in many places: a callee's
signature at a call, an implementation's members at its receiver, a
supertrait at an implementation's type, a struct's fields and an enum's
variants at type arguments, their classes, shapes and models, and the
dictionaries and associated types `type_terms` builds. Today each such
substitution is a list of types, and a projection it creates at a
concrete receiver is resolved by searching.

Here a substitution is a list of types each with the evidence of the
parameter's bounds, `a := (T, e..)`, and the evidence moves with the
type: substituting it into `bound a I .. via p` gives `e` followed along
`p` (the supertrait evidence an implementation carries, below), and
substituting it into `a::N` (`<a as I>::N`) gives `<T as I>::N[e]`.
Every place above takes its evidence from where the substitution comes
from: a call's evidence, an implementation's own (below), a type
instance's, a trait value's.

### Associated types

An associated type at a receiver that is not a type parameter or an
associated type of one is written with its evidence,
`<X as I<B..>>::N[e]`. With `e = impl m <T..; u..> (..)`, it is `m`'s
definition of `N` at `T..` and `u..`; with `e` a bound, it stays
abstract as `a::N` does. That is normalization, and the only one: Core
normalizes associated types by their evidence and never by a search.
Normalization ends: each step goes from `<X as I>::N[e]` to a definition
of an implementation the founded check accepts, below its head
(`core.check.impl.founded.assoc`), and a `seen` guard stays, as in
today's `norm_in`. Type equality is equality after this normalization;
evidence itself takes no part in it, being canonical. Associated types
with their own logical arguments (`I::N<T, U..; u..; t..>`) carry
evidence the same way (G4).

A Core example that writes a concrete projection, such as
`litmus-chapter13/trait-members-an-associated-type-is-the-implementation-s.accept.core`,
keeps its outcome with its evidence written. The build updates the
corpus's Core files to the new syntax; no verdict changes.

### What carries evidence

| Where | Evidence for |
|---|---|
| A call `f<T..; t..>` | each bound of `f`'s type parameters at `T..`, and for a trait member `I::m` the receiver's `Self: I<..>` first |
| A trait value construction (`core.any.construct`) | each bound of each binder at its witness type |
| An implementation `m` | each supertrait of its trait at `m`'s head, and each bound its trait requires of an associated type `m` gives |
| A type instance `S<T..>` of a struct or enum with bounds | each bound of `S`'s type parameters at `T..` (G3) |
| A projection at a concrete receiver | `<X as I>::N[e]`, the receiver's `X: I` |

An implementation `m` is checked under its own evidence: `Self: I` at
its head is `impl m <a..; i..> (bound ..)`, its parameters standing for
themselves and its requirements met by its own bounds. Its members'
signatures, its defaults and its associated types are checked with
`Self` at its head and that evidence. The supertrait evidence it carries
is what `bound a I .. via p` follows when a caller's evidence for `a` is
`impl m ..`.

### Checking evidence

`core.check.evidence`: under the declarations in scope, evidence proves
`X: I<B..; t..>`, with bindings `N = U..`, when

- `impl m <T..; u..> (e..)`: the receiver isn't a type parameter or an
  associated type of one; `m` implements `I`; its head with its
  parameters at `T..` and its indices at `u..` is `X, B..`, and its trait
  indices are `t..`; its index constraints hold; each of `e..` proves the
  requirement of `m` it stands for, at `T..`, with that substitution
  carrying `e..`; and each binding `N = U` is `m`'s definition of `N`
  there.
- `bound a I .. via p`: `a` has a bound `a: J<..>` in scope; `p` is a
  path of supertraits from `J` to `I`, and the bound at its end,
  instantiated along it, is `I<B..; t..>`; and each binding `N = U`
  follows from the bindings in scope, as today.

Each piece of evidence is checked once, by substitution and the equality
above; checking ends with the size of the evidence. No implementation
head is matched against a type; nothing is chosen.

The dictionary of `impl m <T..; u..> (e..)` is `m`'s witness with its
parameters' logical variables at the images of `T..`, its indices at
`u..` and its bounds' dictionaries those of `e..`.

### Elaboration

`elab.evidence`: elaboration writes the evidence for every place in the
table. The typed tree gives part of it today (`ImplRef` in
`Callee.impls` and `ImplDecl.where_impls`), but not all: `ImplRef::Bound`
carries no supertrait path and `ImplRef::Impl` only the opaque indices,
and the typed tree records no evidence for supertraits of
implementations, type instances, trait values or projections.
Elaboration computes what is missing with the type checker's solver,
which already finds it to type the program, and the type checker may
record more of it (a build choice). Elaboration also stops refusing a
bound met through a supertrait in logic
(`elab/src/from_typed/logic.rs`), which evidence makes checkable.

### Erasure and the evaluator

Erasure and the Lean evaluator dispatch by evidence. A frame of a
generic function holds, beside its type arguments, their evidence; a
trait member call in its body names `bound a I .. via p`, which the
frame's evidence for `a`, followed along `p`, turns into
`impl m <T..> (..)`, and `m` names the function. Erasure monomorphizes
the same way and normalizes projections by evidence. The sites are
Rust `erase/src/chapter13/ty.rs` (`impl_at`, `norm`, `fixed`) and
`body.rs`, and Lean `Run.lean` and `Erase.lean`; none searches after
this.

### Proof search

Proof search runs during elaboration (owner, 2026-12-09) and keeps its
own lookup of dictionaries for logical types (`logic.hole.laws`): what
it produces is a term, which Core checks like any other. Its lookup is
elaboration's, not the checker's.

### Sizes of logical types (RFC 0044)

`core.check.impl.founded` is unchanged except for sizes: a logical type
counts each name its term writes, each occurrence counted: each constant,
and each type parameter of the implementation, `a` standing as its
snapshot type `a`, model type `a::model` or model function `a::model_of`.
Its logical variables count nothing. So `LG<T>`, written `LG T::model`,
has size 2 and mentions `T`, `LG<List<T>>` has size 3, as the type
checker counts them, and `impl<T: Tr> Tr for LG<T>` meets the rule as
`Wrap<T>` does. The check that every parameter of an implementation
occurs in its head reads logical types the same way.

With Core no longer searching, its founded check guards normalization by
evidence, and it must accept what the type checker accepts. The two
counts agree except where an index term holds a constant (`Fin<n + 1>`
counts the addition here, nothing there), which can only make Core
stricter; no std or litmus program has such an implementation head.

The owner chose names in the term (G1, 15:38Z), then every constant
(G1a, 18:13Z). The first count (one name plus parameter occurrences) is
built in Rust and Lean on the RFC 0084 build, not pushed; the build moves
it to this one.

## Rules

| Rule | Examples |
|---|---|
| `core.check.evidence` | `litmus/impl-evidence/generic-logical-supertrait.accept.prvb`, `litmus/impl-evidence/derived-generic-logical-relations.accept.prvb`, `litmus/impl-evidence/bound-through-supertrait.accept.prvb`, `litmus/impl-evidence/diamond-bounds.accept.prvb`, `litmus/impl-evidence/concrete-call-bound.accept.prvb`, `litmus/impl-evidence/binding-by-evidence.accept.prvb`, `litmus/impl-evidence/missing-implementation.reject.prvb` |
| `core.check.trait` | `litmus/impl-evidence/generic-logical-supertrait.accept.prvb`, `litmus/impl-evidence/derived-generic-logical-relations.accept.prvb` |
| `core.check.call` | `litmus/impl-evidence/concrete-call-bound.accept.prvb`, `litmus/impl-evidence/missing-implementation.reject.prvb` |
| `core.check.instance` | `litmus/impl-evidence/bounded-struct-instance.accept.prvb` |
| `core.ty.assoc` | `litmus/impl-evidence/associated-type-by-evidence.accept.prvb`, `litmus/impl-evidence/binding-by-evidence.accept.prvb` |
| `core.check.impl.founded` | `litmus/impl-evidence/generic-logical-supertrait.accept.prvb`, `litmus/impl-evidence/logical-head-growing-bound.reject.prvb` |
| `elab.evidence` | `litmus/impl-evidence/concrete-call-bound.accept.prvb`, `litmus/impl-evidence/associated-type-by-evidence.accept.prvb` |

The source examples are programs that must check end to end; most
already do today, and they guard the build against regressions. The two
generic logical ones fail in Core today; they passed on 2026-12-19 only
on the RFC 0084 build with the sizing change and a probe of the rejected
alternative (term matching in Core), so nothing yet shows this design
working. `missing-implementation.reject` is the type checker's
rejection, and today reports P0300 ("could not find yet"), a type
checker gap; the RFC expects P0225. A program the type checker accepts
always has its evidence, so `elab.evidence` and the evidence rules have
no other source rejection.

Their rejections are Core cases, evidence a correct elaborator never
writes, added as Lean `CoreSpecKernelTests` cases exported to
`litmus-chapter13/` in the build: evidence naming an implementation of
another trait; at arguments that do not give the required head; with a
missing or wrong requirement's evidence; `impl` evidence at a type
parameter (a blanket implementation); a `bound` with no such bound in
scope or a broken supertrait path; a binding the evidence does not give;
a call, trait value, type instance or implementation with too few
pieces; two implementations of one name; a projection at a concrete
receiver without evidence. `core.check.impl` and `core.any.construct`
change only in where their bounds' evidence comes from; their existing
examples keep their outcomes, and the corpus's Core files gain the new
syntax with no verdict changed.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | No source change. The type checker's solver stays the one place implementations are selected. |
| Contracts, logic and proofs | Dictionaries in terms are those the evidence names. Coherence keeps them canonical, so no proof changes meaning. |
| Ownership and permissions | None. `Asset<C>` and `Share<C, ..>` carry their `C: Charter` evidence as type instances. |
| Erasure and runtime behavior | Monomorphization reads evidence; the program it produces is the same. |
| Modules, compilation and caching | Core programs grow by the evidence; the checker stops searching. Net compile time to be measured against the 5% rule in the build. |
| C interoperability | None. |
| Diagnostics | Evidence failures are compiler bugs (P0907), as Core failures are today. Users see the type checker's errors, unchanged. |
| Trust model and Lean model | Smaller trusted checker: implementation matching, `ty_of_image`-style read-back and search leave the Core checker in both Rust and Lean. The Lean model changes first. |

## Alternatives

- **Teach Core to match logical heads by term** (the 2026-12-19 probe).
  Smallest change, but it adds inference to the checker, and cannot read
  a run-time parameter back from its model.
- **Lower generic logical types to named types in impl heads.** The
  existing matcher then applies, but Core's named types are all run-time
  types (layout, erasure, snapshot shapes, models), so each would need a
  special case. It fixes the symptom and keeps Core's search.
- **Keep Core's search and leave generic logical implementations out.**
  Derives on generic logical types keep failing.

## Prior art

Lean's kernel never searches for instances: elaboration resolves type
class instances and writes them as explicit arguments, and the kernel
type-checks the resulting terms. Coq is the same. GHC's Core passes
dictionaries explicitly after the type checker resolves them. Rust's
MIR, by contrast, still resolves impls during codegen (`Instance::resolve`).

## Unresolved questions

A fresh adversarial review on 2026-12-19 found 14 problems in the first
draft. The main ones (type equality still searched through
normalization; evidence was not canonical under bounds and diamonds;
bindings were unchecked; the first G4 reversed a Core example) are fixed
above by substitutions that carry evidence, normalization by evidence,
the canonical-evidence rules and the binding clause. Its point on sizes
was G1a, which the owner decided.

The decisions are in [issues/impl-evidence.md](../../issues/impl-evidence.md).

Build sequence: (1) Lean `CoreSpec`: evidence syntax, `checkEvidence`,
substitutions with evidence, normalization by evidence, every site in
the table, `implAt`/`implMatch`/`witnessOf` search removed from the
checker, `Run.lean` and `Erase.lean`, kernel test cases including the
rejections above; (2) Rust Core to match, compared against Lean on the
`litmus-chapter13` corpus; (3) elaboration lowers `ImplRef` and computes
the evidence the typed tree lacks; (4) erasure by evidence; (5) the RFC
0089 litmus cases and std check end to end, and the compile-time gate.
