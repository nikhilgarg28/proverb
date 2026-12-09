# RFC 0030: Recursive and nested logical types

- **Status:** draft
- **Issue:** issues/recursive-logical-types.md
- **Supersedes:** none

## Summary

A struct or enum declared `Logical` may mention itself in its fields, so
lists, trees and expressions can be modelled in the logic:

```
#[derive(Logical)]
enum List<A> { Nil, Cons(A, List<A>) }

#[derive(Logical)]
enum Tree<A> { Node(A, List<Tree<A>>) }        // nested: Tree inside List
```

The owner put recursive logical enums in the end-to-end subset, nested
ones included (2026-12-09). The specification does not say today whether a
logical type may mention itself: `types.class.logical` makes such a type
logical and says nothing more, and only `logic.prop.decl` states strict
positivity, for declared propositions.

This RFC proposes:

1. **The source rule** (`types.logical.recursive`): where a logical type
   may mention itself. Every self-reference is strictly positive, applies
   the type to its own parameters unchanged, and is either direct, inside
   a tuple, or nested as the argument of another logical type at a
   parameter that type uses only strictly positively. Two declarations
   may not mention each other.
2. **The core rule** (`core.decl.inductive`): every logical struct and
   enum of a program is a declaration of an inductive type in the logic.
   The kernel admits it by Lean 4's rules, nested occurrences included,
   and gives it a recursor. Recursive logic fns are elaborated to
   recursor applications, so no unchecked recursive constant enters the
   kernel.
3. **Recursion through nesting** (`logic.fn.total.nested`): a recursive
   call on a part reached through a nested type is justified by a measure,
   using a `size` function the compiler gives every logical type, and not
   by structural recursion.

Accepting this RFC authorizes the rules of
[chapter 32](../../spec/32-proposed-recursive-logical-types.md) and the
revisions it lists to `types.class.logical`, `logic.fn.total` and
`core.syntax.decls`. It changes no accepted program: today the compiler
neither accepts nor checks a recursive logical type (`proverb elab` on one
overflows the stack; see [Motivation](#motivation)).

Nothing in this RFC has run. Its examples are paper examples. What was run
is listed under [Unresolved questions](#unresolved-questions).

## Motivation

Specifications need inductive data. A sorted-insert proof states its
result over a list; a parser's correctness is stated over a syntax tree;
`Seq<A>` itself, declared in `std` by RFC 0020, needs a representation.

```
#[derive(Logical)]
enum List<A> { Nil, Cons(A, List<A>) }

logic fn len<A>(l: List<A>) -> Nat {
    match l { List::Nil => 0, List::Cons(_, t) => 1 + len(t) }
}
```

On `claude/project-thread-q5jiel` (PR 126) this program type-checks only
because the type checker gives `List<A>` no type at all (logical types are
"unknown" to it), and `proverb elab` on it overflows the stack. The core's
logic cannot represent it either: the kernel admits definitions over a
fixed prelude of inductive types (`Nat`, `Int`, `Bool`, `Eq`, ..), and
logical structs and enums are encoded as products and sums of their fields
(`Proverb.EnumModel`), which has no fixed point.

A nested type is the natural way to write a tree whose nodes have any
number of children:

```
#[derive(Logical)]
enum Tree<A> { Node(A, List<Tree<A>>) }
```

Without nesting, every such type needs a hand-written companion
(`enum Forest<A> { Nil, Cons(Tree<A>, Forest<A>) }`), which is mutual
recursion and duplicates `List`'s functions for each companion.

## Design

### Where a logical type may mention itself

A *self-reference* of a logical struct or enum `T` is an occurrence of `T`
in the type of one of its fields or variant payloads. It is allowed when
all three hold.

**Strictly positive.** Each self-reference stands in one of these
positions, and in no other:

- the whole type of a field: `Cons(A, List<A>)`;
- a component of a tuple that is in an allowed position:
  `Node((Expr, Expr))`;
- the result of a logical function type in an allowed position:
  `Lim(Nat -> Ord)` (never its parameter: `Bad(Bad -> Prop)` is rejected);
- an argument of another logical struct or enum `C`, at a parameter `P`
  of `C` that is itself used only strictly positively in `C`'s fields,
  computed by these same rules: `Node(A, List<Tree<A>>)`. This is a
  *nested* occurrence.

A self-reference is never an argument of a permission, of a proof type
`@P`, of a type parameter, of an associated type, of `Snap`, of an opaque
logical type (`Lifetime`, `Asset<C>`, `Addr`, ..), of a trait, or of a
logical type declared outside the program's view (a type whose fields the
declaring crate does not see), and never in a logical index of a
permission or a proof. A type whose parameter appears behind a private
field still counts by its real fields: positivity is a property of the
declaration, computed by the compiler, not of its visible API (see
[Unresolved questions](#unresolved-questions), R2).

**Uniform.** Every self-reference applies `T` to `T`'s own generic
parameters, in order, unchanged: `List<A>` in `List<A>`, never
`List<(A, A)>` or `List<u32>`.

**Not mutual.** No two declarations mention each other, directly or
through others. `enum Even { Z, S(Odd) }` with `enum Odd { S(Even) }` is
rejected; a nested occurrence `List<Tree<A>>` is not mutual, since `List`
does not mention `Tree` in its declaration. This matches `logic.fn.total`,
which has no mutual recursion for now.

Runtime types are unchanged: a struct or enum that is not `Logical` still
cannot contain itself except through an indirection.

### What it means in the core

Every logical struct and enum of a program, recursive or not, is one
*inductive declaration* of the logic (`core.decl.inductive`): its generic
parameters are the inductive type's parameters, each variant (one for a
struct) is a constructor whose arguments are the payload's fields in
order, and the type lives in `Type`. The kernel admits the declaration by
Lean 4's rules for inductive types: parameters uniform, every occurrence
strictly positive, universe levels consistent. It then adds the type, its
constructors, and its recursor with the recursor's computation rules
(iota reduction).

A nested occurrence `C<.., T<ps>, ..>` is admitted as Lean 4's kernel
admits it. The kernel makes an auxiliary inductive type for each nested
application, `C` specialized at `T<ps>`, declared mutually with `T`; it
checks and admits that mutual block; it derives the recursors of the
block, one per type, each taking one motive per type; and it states the
result in terms of the source types again, so that `List<Tree<A>>` and
not the auxiliary name is what every later term mentions. The user never
sees the auxiliary types. Elaboration may name the recursors of the block
(`Tree.rec` with its motive for `List<Tree<A>>`), and no other generated
constant.

Both kernels implement this: the Lean kernel reference by Lean's own
`addDecl`, and the Rust kernel by its own admission, nested elimination
and recursor generation. The request format of `ProofKernel` gains a list
of inductive declarations, admitted in order before its definitions. The
two kernels are compared on the same requests, as their definitions are
today.

Today's encoding of logical structs and enums as sums and products of
their fields (`Proverb.EnumModel`) is replaced by the inductive
declarations, for every logical type and not only recursive ones, so that
there is one representation (decision R1).

### Recursive logic fns

`logic.fn.total` keeps its two justifications, and this RFC says what each
covers.

**Structural.** A recursive call whose argument at one parameter, the
same at every call, is a variable bound by a `match` (at any depth) on
that parameter, at a field whose type is the declaration's type itself or
a tuple containing it. Elaboration makes the function a single
application of the type's recursor, with course-of-values access (Lean's
`below` and `brecOn`, built from the recursor) for calls on a part more
than one constructor deep.

```
logic fn len<A>(l: List<A>) -> Nat {
    match l { List::Nil => 0, List::Cons(_, t) => 1 + len(t) }
}
```

**By measure.** Every other recursive call, including every call on a
part reached through a nested type. The function declares
`#[decreases(e)]`, and at each call the measure must be smaller, a proof
obligation. Elaboration makes the function a well-founded recursion on the
measure (`WellFounded.fix` on `Nat`'s order).

To state measures over recursive types, the compiler gives every logical
struct and enum `T` a pure logic fn `T::size(t: T<ps>) -> Nat` and its
lemmas (`types.logical.size`): the size of a value is one more than the
sum of the sizes of its fields, where a field of a non-recursive, non-logical
or opaque type counts 0, and a nested field counts the size of the container
computed with the element's `size`. For each constructor and each field
the compiler gives the lemma that the field's size is less than the
value's. For a nested field the step from container to element is a lemma
of the container: `List::size_mem`, proved in the source of `List`'s
declaring module, states that each element is smaller than the list.

A helper `sum_counts(kids)` that calls `count` back would be mutual
recursion, which `logic.fn.total` excludes. So the recursion through the
container is written in the function itself, through a function of the
container that hands each element with a proof that it is one
(`List::map_mem` below, a sketch: its exact form is decision R3):

```
#[decreases(Tree::size(t))]
logic fn count<A>(t: Tree<A>) -> Nat {
    match t {
        Tree::Node(_, kids) =>
            1 + List::sum(List::map_mem(kids, |k, h| count(k)))
            // obligation: Tree::size(k) < Tree::size(t), from h by
            // List::size_mem and the generated lemma for Node's second field
    }
}
```

## Rules

| Rule | Examples |
|---|---|
| `types.logical.recursive` | `litmus/types-logical/recursive-list.accept.prvb`, `litmus/types-logical/recursive-negative.reject.prvb` |
| `types.logical.recursive.nested` | `litmus/types-logical/nested-tree.accept.prvb`, `litmus/types-logical/nested-through-negative.reject.prvb` |
| `types.logical.recursive.uniform` | `litmus/types-logical/recursive-list.accept.prvb`, `litmus/types-logical/recursive-non-uniform.reject.prvb` |
| `types.logical.recursive.mutual` | `litmus/types-logical/nested-tree.accept.prvb`, `litmus/types-logical/recursive-mutual.reject.prvb` |
| `types.logical.size` | `litmus/types-logical/size-of-field.accept.prvb`, `litmus/types-logical/size-declared-by-source.reject.prvb` |
| `logic.fn.total.nested` | `litmus/types-logical/structural-length.accept.prvb`, `litmus/types-logical/nested-without-measure.reject.prvb` |
| `core.decl.inductive` | `litmus/types-logical/recursive-list.accept.prvb`, `litmus/types-logical/recursive-negative.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new check on `#[derive(Logical)]` declarations (P0237). `size` is a generated associated logic fn of every logical struct and enum; a user declaration named `size` on such a type clashes (P0219). |
| Contracts, logic and proofs | Recursive logic fns over these types; `match` refinement (`logic.match.refine`) applies to them unchanged. Equality is Lean's `Eq`, so `===` is structural with no new rule. |
| Ownership and permissions | None: permissions may not be recursive (a recursive `perm` record is a separate question, R4). A logical type that contains a permission is not recursive (`types.logical.recursive` forbids a self-reference as the argument of a permission, and such a type is a permission record, not data). |
| Erasure and runtime behavior | None: logical types erase. |
| Modules, compilation and caching | Positivity of a nested occurrence reads the declaration of the container, which may be in another crate: the check reads that crate's signatures, already an input of type checking. The auxiliary types are per program, built where the declaration is checked. |
| C interoperability | None. |
| Diagnostics | P0237 names the self-reference and the position that is not allowed, in source terms (the field, and the type it is an argument of). It never mentions auxiliary types, recursors or `brecOn`. A recursive call that is neither structural nor covered by a measure keeps P0312. |
| Trust model and Lean model | The kernel's trusted base grows by the admission of inductive declarations in both kernels. Lean's own kernel is the reference; the Rust kernel is compared against it on every request. No assumption is added. |

## Alternatives

- **Direct recursion only, nesting later.** The recommendation before the
  owner's decision. Simpler kernels (no auxiliary types) but every tree
  needs a hand-written companion type, which is mutual recursion.
- **Encode recursive types as fixed points in the existing vocabulary**
  (W-types, or `Nat -> Option` streams). No new kernel admission, but
  terms and proofs become unreadable and positivity is still needed to
  build the encoding; diagnostics would leak the encoding.
- **Mutual declarations as the source form of nesting** (as Lean 3 and
  Coq users wrote before nested support). Rejected by the owner's choice
  of nesting, and it needs mutual logic fns, which `logic.fn.total`
  excludes.
- **Structural recursion through nesting** (Lean 4.12+'s structural
  recursion over nested inductives, which elaborates to the block's
  recursors with one motive per auxiliary type). The source would need
  mutually recursive logic fns, one per auxiliary type, or a recursion
  through a higher-order function of the container (`map`), whose
  structural check needs the container's body. Deferred: R3.
- **Keep sum-and-product encoding for non-recursive types** and inductive
  declarations only for recursive ones: two representations of the same
  source form, which every later stage must distinguish. Decision R1.

## Prior art

- Lean 4 kernel (`src/kernel/inductive.cpp`): admission of inductive
  families, strict positivity, nested inductives by translation to
  auxiliary mutual types (`elim_nested_inductive`), recursor generation.
  This RFC adopts its rules for non-indexed types.
- Lean 4 `SizeOf` and `sizeOf_lt_of_mem`; `WellFounded.fix`; structural
  recursion via `below`/`brecOn`.
- Coq: nested inductives admitted directly with a guard checker; Agda: the
  same with sized types optional. Both reach the same strict-positivity
  condition through parameters.
- Dafny datatypes: recursion allowed, with a well-foundedness check and a
  built-in `<` on datatype values used for `decreases`.

## Unresolved questions

See [recursive-logical-types](../../issues/recursive-logical-types.md).

| # | Question | Recommended |
|---|---|---|
| R1 | Do all logical structs and enums become inductive declarations, replacing the sum/product encoding, or only recursive ones? | All: one representation |
| R2 | Does positivity through a container read its private fields? | Yes: positivity is a property of the declaration, so `Seq<Tree>` is allowed when `Seq`'s representation is positive, whatever its visibility. A crate that changes a private field so that a parameter stops being positive breaks its clients, and that is a semver-relevant change |
| R3 | How does a logic fn recurse through a nested container? | By measure: generated `size` and a container lemma `size_mem`; `std` gives `Seq` (RFC 0020) `size_mem` and an `attach`-like function returning elements with their membership proofs. Structural recursion through nesting later |
| R4 | May a `perm` record be recursive (an ownership predicate for a linked list)? | Not in this RFC: it needs fold and unfold steps for permissions, a separate RFC |

Implementation order, once accepted: (1) the kernel request format with
inductive declarations, Lean side by `addDecl`; (2) the Rust kernel's
admission, nested elimination, recursors and iota, compared with Lean on
generated and litmus declarations; (3) the source check in type checking
and in `Reference/Types.lean`, compared by `lean-compare types`; (4)
elaboration of structural recursion to recursors and of measures to
`WellFounded.fix`; (5) generated `size` and lemmas.

What was run: `proverb typecheck` and `proverb elab` on the `List`/`len`
program above, on PR 126's branch: type checking accepts it without typing
`List`, elaboration overflows its stack.
