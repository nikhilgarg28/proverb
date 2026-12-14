# RFC 0031: Recursive and nested logical types

- **Status:** accepted
- **Issue:** issues/recursive-logical-types.md
- **Supersedes:** none

## Summary

A struct or enum declared `Logical` may mention itself in its fields, so
lists, trees and expressions can be modelled in the logic:

```
#[derive(Logical)]
enum List<A: Logical> { Nil, Cons(A, List<A>) }

#[derive(Logical)]
enum Tree<A: Logical> { Node(A, List<Tree<A>>) }      // nested: Tree inside List
```

The owner put recursive logical enums in the end-to-end subset, nested
ones included (2026-12-09). The specification does not say whether a
logical type may mention itself: `types.class.logical` makes such a type
logical and says nothing more, and only `logic.prop.decl` states strict
positivity, for declared propositions.

This RFC proposes:

1. **The source rules** (`types.logical.recursive*`): a self-reference is
   a whole field, or the argument of another logical type at a parameter
   that type uses positively (nested); it applies the type to its own
   parameters; no cycle of declarations; and a recursive type holds no
   permission, no runtime field and no proof that mentions it.
2. **The core rule** (`core.decl.inductive`): every logical struct and
   enum is an inductive declaration of the logic. The kernel admits it by
   Lean 4's rules, nested occurrences included, and adds its recursor.
   The kernel request format, the names and the shape of recursors are
   fixed here so that two kernels can be compared.
3. **Recursion** (`logic.fn.total.nested`, `types.logical.size`): a call
   on a direct recursive field is structural; any other recursive call,
   every call through a nested container included, needs a measure. The
   compiler gives every logical type a size, with its equations, so that
   measures over nested types are provable with arithmetic alone.

Accepting this RFC authorizes the rules of
[chapter 33](../../spec/33-proposed-recursive-logical-types.md) and the
revisions it lists. It changes no accepted program: today the compiler
neither types nor elaborates a recursive logical type.

Nothing in this RFC has run. Its examples are paper examples. What was run
is listed at the end.

## Motivation

Specifications need inductive data. A sorted-insert proof states its
result over a list; a parser's correctness over a syntax tree; RFC 0020's
`Seq<A>` needs a representation.

```
#[derive(Logical)]
enum List<A: Logical> { Nil, Cons(A, List<A>) }

logic fn len<A: Logical>(l: List<A>) -> Nat {
    match l { List::Nil => 0, List::Cons(_, t) => 1 + len(t) }
}
```

On `claude/project-thread-q5jiel` (PR 126) this program type-checks only
because the type checker gives `List<A>` no type, and `proverb elab` on it
overflows its stack. The core cannot represent it: the kernel admits
definitions over a fixed prelude of inductive types (`Nat`, `Int`, `Bool`,
`Eq`, ..), and logical structs and enums are encoded as sums and products
of their fields (the kernel adapter's `lower`), which has no fixed point.

A tree with any number of children is naturally nested:

```
#[derive(Logical)]
enum Tree<A: Logical> { Node(A, List<Tree<A>>) }
```

Without nesting, it needs a companion type (`Forest<A>`) declared mutually
with it, and a copy of every `List` function for the companion.

## Design

### Where a logical type may mention itself

A *self-reference* of a logical struct or enum `T` is an occurrence of `T`
in the declared type of one of its fields or variant payload fields.

**Positions** (`types.logical.recursive`). A self-reference is either

- the whole declared type of a field: `Cons(A, List<A>)`, a *direct*
  self-reference; or
- an argument of another logical struct or enum `C`, or of a tuple type,
  at a parameter that `C` uses only in these same positions in its own
  fields and that `C` declares with no bound other than `Logical`
  (`types.logical.recursive.nested`): `Node(A, List<Tree<A>>)`,
  `Pair((Expr, Expr))`. This is a *nested* self-reference. A tuple is
  treated as a logical struct with one parameter per component.

It is nowhere else. In particular a self-reference is never inside a
logical function type (on either side), a proof type, a permission, a
type parameter's argument, an associated type, `Snap`, `ModelOf`, an
opaque logical type (`Lifetime`, `Asset<C>`, `Addr`, ..) or a trait, and
never in a logical index. Positive positions in function results
(`Lim(Nat -> Ord)`) are admissible in the kernel but are left out: no
recursion rule could use them yet.

Positivity through `C` reads `C`'s declaration, private fields included
(decision R2), so `Seq<Tree<A>>` is allowed when RFC 0020's `Seq` is
represented positively.

**Uniform** (`types.logical.recursive.uniform`). Every self-reference
applies `T` to `T`'s generic parameters, in order, unchanged.

**No cycles** (`types.logical.recursive.mutual`). The items a field's
type mentions, and transitively the items theirs mention, do not include
`T` except through the self-references above. "Mentions" covers types,
logic fns, declared propositions, logical constants and implementations
named in any field, proof field or index. So mutual types (`Even`/`Odd`)
and a type whose proof field calls a logic fn over the type itself
(induction-recursion) are both rejected.

**Contents** (`types.logical.recursive.contents`). A recursive logical
type (one with a self-reference) has no permission field, no field of a
runtime type, and no proof field whose proposition mentions the type
itself or a field of it, directly or through nesting. A proof field about
other fields is allowed:

```
#[derive(Logical)]
enum Pos { One, Succ(n: Nat, h: @(n > 0), rest: Pos) }   // allowed
```

A proof in `Prop` about the type itself would put it inside `Eq` or a
binder's domain, which is not strictly positive, and a recursive
permission is an ownership predicate needing fold and unfold steps
(decision R4).

**Parameters** (decision R5). The type parameters of a logical struct or
enum are bounded by `Logical`, written or not, and range over logical
types in `Type`: not proof types (`@P` lives in `Prop`) and not runtime
types. `List<u32>` is written `List<Snap<u32>>`; `List<@P>` is rejected.

Violations are P0239 (a new code: P0237 is taken). Its message names the
field and the position in source terms, such as "`Bad` cannot appear
inside a function type in a field of `Bad::B`". The diagnostics page
lands with the build.

Runtime types are unchanged by this RFC.

### What it means in the core

**Declarations** (`core.decl.inductive`). Every logical struct and enum of
a program, recursive or not (decision R1), is one inductive declaration
of the logic, in `Type`. Snapshots of runtime structs and enums keep
today's sum and product encoding: a logical type has no runtime field, so
the two never overlap.

```
inductive T (A1 : Type) .. (An : Type) : Type
  | V1 : (f11 : U11) -> .. -> T A1 .. An
  | ..
```

with one parameter per type parameter, one constructor per variant (one,
named `mk`, for a struct), and one constructor argument per field, in
order, of the field's logical type. A recursive type has no logical
indices (`types.logical.recursive.contents`); a non-recursive indexed
declaration keeps today's treatment of its indices.

**Admission.** The kernel admits a declaration by Lean 4's rules for
inductive types without indices: uniform parameters, strict positivity of
each occurrence, and constructor argument types in `Type` or `Prop`. A
nested occurrence `C (.. T As ..)` is admitted as Lean 4's kernel admits
it: an auxiliary type is made by specializing `C` at `T As`, one for each
distinct nested application, in order of first occurrence (a left-to-right
walk of constructors and their argument types, the auxiliary types'
constructors included as they are made); `T` and the auxiliaries are
checked as one mutual block; the block's recursors are derived; and every
constant is restated in terms of the source types, so no later term names
an auxiliary type. A tuple is the prelude's `Prod` for this purpose.

**Recursors.** For a block of `T` and auxiliaries `C1 .. Ck` the kernel
adds `T.rec` and `T.rec_1` .. `T.rec_k`, each of Lean 4's shape:

```
T.rec.{u} : {A1 .. An : Type} ->
  (motive : T A.. -> Sort u) -> (motive_1 : C1 (T A..) -> Sort u) -> .. ->
  (one minor premise per constructor of T, then of C1, .., in that order) ->
  (t : T A..) -> motive t
```

Each minor premise takes the constructor's arguments, then one induction
hypothesis for each argument whose type is in the block, in argument
order. Iota reduction applies a recursor to a constructor application.
The motive's universe is a parameter: `u = 0` proves by induction, `u = 1`
defines a value. Recursors and the prelude constants below may have
universe parameters, instantiated at concrete levels at each use; source
definitions and the definitions elaboration generates have none, so
elaboration generates `below` and `brecOn` once per level it uses.

**Request format.** `ProofKernel.Request` gains
`inductives : List Inductive`, admitted in order before `definitions`:

```
structure Ctor      where name : String; type : Term
structure Inductive where name : String; params : Nat; type : Term; ctors : List Ctor
```

`type` is the Pi type over the parameters ending in `Type`; a constructor
type is a closed Pi type over the parameters then the fields. A failed
admission rejects the request, as a failed definition does. The Lean
reference admits by `addDecl (.inductDecl ..)`; the Rust kernel implements
admission, nested elimination, recursor generation and iota itself, and
its prelude inductives (`Bool`, `Nat`, `Int`, `Eq`, `PUnit`, `PSigma`,
today hand-written) go through the same admission, so there is one
mechanism; only `Nat` and `Int` literal arithmetic stays primitive. Both
kernels are compared on every request: the verdict, and the types of the
constants admission adds, which are exactly the types, their constructors
and the recursors (`casesOn`, `below` and `brecOn` are elaboration's).
The core program format (`core.syntax.programs`, the Lean `Program`, and
the `litmus-chapter13` export) gains the same list of inductive
declarations, which the checker's logical environment is built from.

**Prelude.** Measures need `Acc`, `Acc.rec`, `WellFounded`,
`WellFounded.fix`, `WellFounded.fix_eq` and the well-foundedness of `<`
on `Nat`, and course-of-values recursion needs `PProd`, `PProd.mk` and
`PProd.rec`. They join the fixed prelude of both kernels. `Acc` is an
indexed family in `Prop` with large elimination, which admission without
indices does not cover, so `Acc`, `Acc.rec`, `WellFounded` and its
constants are fixed prelude constants with written types, as `Eq.rec` is
today, not admitted declarations.

**Elaboration.** A recursive logic fn is a recursor application
(structural) or `WellFounded.fix` on its measure; never a recursive
constant. A `WellFounded.fix` body does not unfold definitionally, so the
compiler generates for each measured logic fn its unfolding equation,
proved from `WellFounded.fix_eq`, and `unfold!` (chapter 22) gives that
equation. Elaboration may use the recursors, `below` and `brecOn` built
from them, `WellFounded.fix` and `fix_eq`, and no other generated constant.

### Recursion

**Structural** (`logic.fn.total.nested`). A recursive call is structural
when its argument, at one parameter that is the same for every recursive
call of the function, is a variable bound by a `match` (at any depth of
nested patterns) on that parameter, at a direct self-reference: a field
of a constructor of `T` itself whose declared type, before any
instantiation, is `T<ps>`. A variable reached through a nested container
or a tuple is not.

```
logic fn len<A: Logical>(l: List<A>) -> Nat {
    match l { List::Nil => 0, List::Cons(_, t) => 1 + len(t) }   // structural
}
```

**By measure.** Every other recursive call. The function declares
`#[decreases(e)]`; at each recursive call the measure is smaller, a proof
obligation (`logic.fn.total`).

**Size** (`types.logical.size`). So that measures over recursive types
are provable by arithmetic, the compiler gives every logical struct and
enum `T<A1..An>` a pure logic fn

```
T::size_by(t: T<A..>, s1: A1 -> Nat, .., sn: An -> Nat) -> Nat
```

and, when `T` has no type parameters, `T::size(t: T) -> Nat`, which is
`size_by` with no functions. A value's size is one more than the sum over
its fields of the field's size: a field of type parameter `Ai` counts
`si`; a field of a logical struct or enum type `D<Bs>` counts
`D::size_by(field, size of each B)`, which for a self-reference is the
function being defined; a tuple the sum of its components; any other
field 0. The compiler gives one equation per constructor,
`T::size_eq_<Variant>`, stating that sum, so a measure obligation reduces
to arithmetic. `size_by` is built on the block's recursors, as Lean's
generated `sizeOf` is. It is public; its equations are visible where the
constructor's fields are (`types.logical.model.visibility`), so a type
with private fields such as `Seq` states its own public lemmas about
sizes.

Recursion through a nested container is one function over the container,
with no closure and no mutual recursion:

```
logic fn tree_size(t: Tree<Nat>) -> Nat { Tree::size_by(t, zero) }
logic fn zero(n: Nat) -> Nat { 0 }

#[decreases(List::size_by(ts, tree_size))]
logic fn count_all(ts: List<Tree<Nat>>) -> Nat {
    match ts {
        List::Nil => 0,
        List::Cons(Tree::Node(_, kids), rest) => 1 + count_all(kids) + count_all(rest),
    }
}
```

Both obligations follow from `List::size_eq_Cons` and `Tree::size_eq_Node`
by arithmetic. Passing a named logic fn (`tree_size`, `zero`) as a value
of a logical function type is decision R3.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.recursive` | `litmus/types-logical/recursive-list.accept.prvb`, `litmus/types-logical/recursive-negative.reject.prvb` |
| `types.logical.recursive.nested` | `litmus/types-logical/nested-tree.accept.prvb`, `litmus/types-logical/nested-through-negative.reject.prvb` |
| `types.logical.recursive.uniform` | `litmus/types-logical/recursive-list.accept.prvb`, `litmus/types-logical/recursive-non-uniform.reject.prvb` |
| `types.logical.recursive.mutual` | `litmus/types-logical/nested-tree.accept.prvb`, `litmus/types-logical/recursive-mutual.reject.prvb`, `litmus/types-logical/recursive-through-logic-fn.reject.prvb` |
| `types.logical.recursive.contents` | `litmus/types-logical/recursive-proof-of-other-field.accept.prvb`, `litmus/types-logical/recursive-proof-about-self.reject.prvb` |
| `types.logical.size` | `litmus/types-logical/size-equation.accept.prvb`, `litmus/types-logical/size-declared-by-source.reject.prvb` |
| `logic.fn.total.nested` | `litmus/types-logical/structural-length.accept.prvb`, `litmus/types-logical/nested-without-measure.reject.prvb` |
| `core.decl.inductive` | `litmus/types-logical/recursive-list.accept.prvb`; its rejections are kernel corpus cases (implementation step 1), since the source rules reject every such program first |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new check on logical structs and enums (P0239). `size_by`, `size` and `size_eq_<V>` are given by the compiler to every logical struct and enum; a source declaration of one of them on such a type clashes (P0219). |
| Contracts, logic and proofs | Recursive logic fns. `match` refinement (`logic.match.refine`) is unchanged. `===` is the kernel's `Eq`, structural, with no new rule. `unfold!` of a measured logic fn gives its generated equation. |
| Ownership and permissions | A recursive logical type has no permission field (`types.logical.recursive.contents`); recursive `perm` records are decision R4. |
| Erasure and runtime behavior | None: logical types erase. Snapshots of runtime types are unchanged; a runtime type cannot contain itself today, so no structural model is recursive (decision R6). |
| Modules, compilation and caching | Positivity through a container reads its declaration, possibly in another crate, from the signatures type checking already reads. Changing a private field so that a parameter stops being positive breaks the crate's clients (R2); RFC 0020's claim that `Seq`'s private representation "may change without changing a client" holds only among positive representations. |
| C interoperability | None. |
| Diagnostics | P0239 names the field and position in source terms. No message mentions auxiliary types, `rec_1`, `brecOn` or `WellFounded`; a failed measure obligation is shown as the source inequality between the sizes. A recursive call that is neither structural nor measured stays P0312. |
| Trust model and Lean model | The kernels' trusted base grows by inductive admission and the prelude additions above, in both kernels. Lean's own kernel is the reference; the Rust kernel is compared with it on every request. No assumption is added. |

RFC 0020 depends on this RFC if `Seq`'s representation is recursive; the
owner decides the two in this order.

## Alternatives

- **Direct recursion only, nesting later.** Simpler kernels, but each tree
  needs a mutual companion type. Superseded by the owner's decision.
- **Fixed-point encodings** (W-types) in today's vocabulary. No new
  admission, but terms and diagnostics would expose the encoding.
- **Structural recursion through nesting** (Lean 4.12+). Needs mutual
  logic fns or a check that reads the container's functions. Deferred: a
  later RFC can relax `logic.fn.total.nested`.
- **Sum/product encoding kept for non-recursive types** (R1 (b)): two
  representations of one source form.
- **Typeclass-based size** (Lean's `SizeOf`). Needs instance resolution in
  the logic; `size_by` with explicit element sizes needs none.
- **Positive function-type fields** (`Lim(Nat -> Ord)`). Admissible, but
  neither recursion rule can recurse through them; left for a later RFC.

## Prior art

- Lean 4's kernel (`src/kernel/inductive.cpp`): strict positivity, nested
  inductives by auxiliary mutual types, recursor generation; this RFC
  adopts its rules and recursor shape for types without indices.
- Lean 4's `SizeOf`, generated `sizeOf_spec` lemmas; `WellFounded.fix` and
  `fix_eq`; `below`/`brecOn`.
- Coq and Agda admit nested types with a positivity check that reaches the
  same condition through parameters.
- Dafny datatypes: recursion with a built-in well-founded order on values
  for `decreases`.

## Unresolved questions

See [recursive-logical-types](../../issues/recursive-logical-types.md):
R1 every logical type an inductive (rec: yes); R2 positivity reads private
fields (rec: yes); R3 a named logic fn as a value of a logical function
type (rec: yes, needed by `size_by`); R4 recursive perms (rec: later RFC);
R5 parameters are logical types in `Type` (rec: yes); R6 structural models
of recursive runtime types (rec: decide with the RFC that lets a runtime
type contain itself).

Implementation order, once accepted:

1. Request format with inductive declarations; Lean side by `addDecl`;
   kernel corpus cases that must be rejected: non-positive, non-uniform,
   bad universe, nested through a negative or an indexed type.
2. Rust kernel: admission, nested elimination, recursors, iota; compared
   with Lean on the corpus and on generated declarations.
3. Prelude additions in both kernels.
4. The source checks in type checking and `Reference/Types.lean`,
   compared by `lean-compare types`.
5. Elaboration: structural recursion to recursors; measures to
   `WellFounded.fix` with generated equations; generated `size_by` and
   its equations.

What was run: `proverb typecheck` and `proverb elab` on the `List`/`len`
program on PR 126's branch (type checking accepts it without typing
`List`; elaboration overflows its stack), and `proverb parse` on every new
litmus file (all parse; none is type-checked meaningfully today).
