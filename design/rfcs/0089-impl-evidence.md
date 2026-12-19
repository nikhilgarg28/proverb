# RFC 0089: Elaboration names the implementation evidence; Core only checks it

- **Status:** draft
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
that implementation's own bounds; or which bound in scope; or which
built-in class. Core checks each piece of evidence by substitution and
equality only. It never matches an implementation head against a type,
and the functions that do so leave the checker.

The type checker already computes this evidence (`ImplRef` in the typed
tree: `Callee.impls`, `ImplDecl.where_impls`, `ImplDecl.super_impls`).
Elaboration lowers it instead of dropping it.

The RFC also carries a small change to RFC 0044's sizes, which the owner
chose on 2026-12-19 15:38Z: a logical type in an implementation head
counts as one name plus the type parameters its term names.

Accepting it authorizes: a Core syntax change (evidence on calls, trait
value constructions, bounded type instances and
implementations, and a name on each implementation); the checker rule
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
    | builtin I T                  a class the compiler provides
```

- `impl m <T..; u..> (e..)`: the implementation named `m`, its type
  parameters at `T..`, its logical indices at `u..`, and `e..` the evidence
  of its bounds, one for each bound of each of its type parameters in
  declaration order (as `ImplRef::Impl` lists them).
- `bound a I <B..; t..> via p`: the bound `a: J<..>` the declaration in
  scope gives its type parameter `a` (or an associated type of one), and
  the path `p` of supertraits from `J` to `I` (empty when `J` is `I`).
- `builtin I T`: a tuple's classes, a tuple scope (RFC 0030), a closure
  type's trait (RFC 0024): the cases `ImplRef::Builtin` covers.

Implementations get names. Elaboration names each the way it names
functions (its source path, unique in the program), and Core rejects two
implementations of one name.

### What carries evidence

Each place where Core checks today that a bound holds now carries its
evidence, in the order the declaration lists the bounds:

| Where | Evidence for |
|---|---|
| A call `f<T..; t..>` | each bound of `f`'s type parameters at `T..`, and for a trait member `I::m` the receiver's `Self: I<..>` first |
| A trait value construction (`core.any.construct`) | each bound of each binder at its witness type |
| An implementation | each supertrait of its trait, each `where` bound of its trait, each bound required of an associated type it gives |
| A type instance `S<T..>` of a struct or enum with bounds | each bound of `S`'s type parameters at `T..` |

An associated type of a type parameter, `a::N` or `<a as I>::N`, keeps
the form it has now and needs no evidence: the bound in scope is its
evidence, as today. Elaboration writes no associated type at any other
receiver: it writes the type the implementation defines, which the type
checker already knows (G4). Core still meets such a projection inside its
own work, when a call substitutes a type for a parameter in the callee's
signature; it resolves it from the evidence that came with the type.

### Checking evidence

`core.check.evidence`: evidence proves `X: I<B..; t..>` under the
declarations in scope when

- `impl m <T..; u..> (e..)`: `m` implements `I`; its head with its
  parameters at `T..` and its indices at `u..` is `X, B..` and its trait
  indices are `t..`, as types and terms are equal today (after
  resolving the associated types the substitution makes, by their evidence); its index constraints
  hold; and each `e` proves the matching bound of `m` with `T..`
  substituted.
- `bound a I .. via p`: `a` has a bound `a: J<..>` in scope, `p` is a
  path of supertraits from `J` to `I`, and the bound at the end of the
  path, instantiated along it, is `I<B..; t..>`.
- `builtin I T`: `T` has the class by the existing rule for it.

That is a finite check per piece of evidence, by substitution and the
equality Core already has. No implementation head is matched against a
type; nothing is chosen.

Where today Core finds a dictionary (`witness_of`) or an associated type
(`norm_ty`) by searching, it reads it off the evidence: the dictionary of
`impl m <T..> (e..)` is `m`'s witness with its parameters' logical
variables replaced by the images of `T..` and its bounds' dictionaries by
those of `e..`; when a call substitutes `T` for a type parameter `a`,
the evidence for `a`'s bounds goes with it, so that `a::N` in the callee's
signature becomes the definition of `N` in the implementation the
evidence names, at its arguments.

### Coherence stays

The overlap test of `core.check.impl` stays: two implementations of one
trait whose heads unify are still rejected, once per program. It is a
check of declarations, not a search, and it keeps evidence canonical:
any two pieces of evidence for one requirement name the same
implementation, so the dictionaries they give are equal and no proof
depends on which one elaboration wrote.

### Elaboration

`elab.evidence`: elaboration lowers each `ImplRef` of the typed tree to
evidence, and writes evidence at every place the table lists. It writes
the type an associated type at a concrete receiver stands for, never the
projection. Evidence the typed
tree does not give (a type instance of a bounded struct, the bounds of
an associated type an implementation gives) is computed in elaboration
by the type checker's solver, which already finds it to type the
program.

### Erasure and the evaluator

Erasure monomorphizes by evidence: a call's evidence names the
implementation each trait member resolves to at the call's types, so
`impl_at_types` goes. The Lean evaluator (`Run.lean`) dispatches the
same way.

### Proof search

Proof search runs during elaboration (owner, 2026-12-09) and keeps its
own lookup of dictionaries for logical types (`logic.hole.laws`): what
it produces is a term, which Core checks like any other. Its lookup is
elaboration's, not the checker's.

### Sizes of logical types (RFC 0044)

`core.check.impl.founded` is unchanged except for sizes: a logical type
counts as one name plus each occurrence of a type parameter its term
names, `a` standing as its snapshot type `a`, model type `a::model` or
model function `a::model_of`. Its other names and its logical variables
count nothing. So `LG<T>`, written `LG T::model`, has size 2 and mentions
`T`, and `impl<T: Tr> Tr for LG<T>` meets the rule as `Wrap<T>` does.
The check that every parameter of an implementation occurs in its head
reads logical types the same way. Built in Rust and Lean on 2026-12-19
(not yet pushed); its unit tests pass.

## Rules

| Rule | Examples |
|---|---|
| `core.check.evidence` | `litmus/impl-evidence/generic-logical-supertrait.accept.prvb`, `litmus/impl-evidence/derived-generic-logical-relations.accept.prvb`, `litmus/impl-evidence/bound-through-supertrait.accept.prvb`, `litmus/impl-evidence/concrete-call-bound.accept.prvb`, `litmus/impl-evidence/missing-implementation.reject.prvb` |
| `core.check.trait` | `litmus/impl-evidence/generic-logical-supertrait.accept.prvb`, `litmus/impl-evidence/derived-generic-logical-relations.accept.prvb` |
| `core.check.call` | `litmus/impl-evidence/concrete-call-bound.accept.prvb`, `litmus/impl-evidence/missing-implementation.reject.prvb` |
| `core.ty.assoc` | `litmus/impl-evidence/associated-type-by-evidence.accept.prvb` |
| `core.check.impl.founded` | `litmus/impl-evidence/generic-logical-supertrait.accept.prvb` |
| `elab.evidence` | `litmus/impl-evidence/concrete-call-bound.accept.prvb`, `litmus/impl-evidence/associated-type-by-evidence.accept.prvb` |

The source examples show programs that must check end to end. Run on
2026-12-19 with the RFC 0084 build plus the sizing change and a probe of
the rejected alternative (term matching in Core): the five accept cases
check there; on that build without the probe, the two generic logical
ones fail in Core. `missing-implementation.reject` reports P0300 ("could
not find yet") today, a type checker gap; the RFC expects the type
checker's P0225. Core-level
rejections, evidence a correct elaborator never writes, are Lean
`CoreSpecKernelTests` cases exported to `litmus-chapter13/` in the build:
evidence naming an implementation of another trait; at arguments that do
not give the required head; with a missing or wrong bound evidence; a
`bound` with no such bound in scope or a broken supertrait path; a call,
trait value or bounded type with too few pieces; two implementations of
one name; an associated type written at a concrete receiver.
Rejections of `core.check.trait`, `core.ty.assoc` and
`core.check.impl.founded` are of the same kind (a program elaboration
would not produce) and are Core cases; `elab.evidence` has no source
rejection, since a program the type checker accepts always has its
evidence. `core.check.impl.founded`'s existing rejection fixtures keep
their outcomes.
`core.check.instance`, `core.check.impl` and `core.any.construct` change
only in where their bounds' evidence comes from; their existing examples
keep their outcomes.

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

The decisions are in [issues/impl-evidence.md](../../issues/impl-evidence.md).

Build sequence: (1) Lean `CoreSpec`: evidence syntax, `checkEvidence`,
every site in the table, `implAt`/`implMatch`/`witnessOf` search removed
from the checker and `Run.lean`, kernel test cases including the
rejections above; (2) Rust Core to match, compared against Lean on the
`litmus-chapter13` corpus; (3) elaboration lowers `ImplRef` and computes
the evidence the typed tree lacks; (4) erasure by evidence; (5) the RFC
0089 litmus cases and std check end to end, and the compile-time gate.
