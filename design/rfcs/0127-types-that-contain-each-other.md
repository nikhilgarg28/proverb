# RFC 0127: Types that contain each other

- **Status:** draft
- **Issue:** issues/types-that-contain-each-other.md
- **Supersedes:** none

## Summary

Syntax trees are types that contain each other:

```proverb
enum Expr { Lit(u32), Add(Box<Expr>, Box<Expr>), Block(Box<Stmt>, Box<Expr>) }
enum Stmt { Skip, Let(Box<Expr>) }
```

[RFC 0108](0108-recursive-types-in-proofs.md) lets proofs see inside a type
that contains itself, and leaves these out (its Q6).
[RFC 0031](0031-recursive-logical-types.md) leaves them out for logical types.
This RFC adds both. It also lets logic fns call each other, because a function
over `Expr` needs one over `Stmt` that calls it back.

Accepting it authorizes the rules of
[chapter 127](../../spec/127-proposed-types-in-groups.md) and the revisions that
chapter lists. It is built after RFC 0108, on which it depends. No part of it is
built. What was run is at the end.

## Motivation

With `Box` and `Vec` (#463) these two types compile and run. Nothing about their values can be proved, and
no logic fn can describe them. The way out today is one enum with both kinds of
node, so that `Let(Let(..), ..)` type checks and every function has arms that
cannot happen. Compilers, parsers, interpreters, file systems (a directory has
entries, an entry may be a directory) and document trees all have this shape.

## Design

### The types

There is nothing to write. Types that contain each other form a *group*, and
the compiler finds it:

```proverb
#[derive(!Discard)]
struct Stmt { line: u32, value: Option<Box<Expr>> }

fn empty(line: u32) -> (s: Stmt) gives(@(s.line === line), @(s.value === None)) {
    Stmt { line, value: None }
}
```

The members may be in different modules and files, in any order (Q1). RFC
0108's conditions hold for the group as they do for one type. A container
between two members may only store them, and a proof field may not be about
parts that contain a member. When one member breaks a condition, no member has
a value in proofs, because each one's value contains the others'. The message
names the member and the field.

Members have the same type parameters and pass them on unchanged (Q2):

```proverb
struct Dir<T> { tag: T, first: Option<Box<Entry<T>>> }
struct Entry<T> { tag: T, dir: Dir<T>, next: Option<Box<Entry<T>>> }   // allowed

enum Expr<A: Logical> { Lit(A), Block(Stmt<A, Nat>) }                  // error
enum Stmt<A: Logical, L: Logical> { Skip(L), Let(Expr<A>) }
```

A pair of an `Expr` and a `Stmt` in a field is no problem: `(Expr, Stmt)` and
`Option<Box<Stmt>>` use members as arguments, and are not members.

### Functions that call each other

```proverb
#[decreases(Expr::size(e))]
logic fn literals(e: Snap<Expr>) -> Nat {
    match e {
        Expr::Lit(_x) => 1,
        Expr::Add(a, b) => {
            let whole = Expr::size_eq_Add(a, b);
            let left = Box::smaller(a, Expr::size);
            let right = Box::smaller(b, Expr::size);
            literals(Box::value(a)) + literals(Box::value(b))
        },
        Expr::Block(s, b) => {
            let whole = Expr::size_eq_Block(s, b);
            let first = Box::smaller(s, Stmt::size);
            let rest = Box::smaller(b, Expr::size);
            literals_in(Box::value(s)) + literals(Box::value(b))
        },
    }
}

#[decreases(Stmt::size(s))]
logic fn literals_in(s: Snap<Stmt>) -> Nat {
    match s {
        Stmt::Skip => 0,
        Stmt::Let(e) => {
            let whole = Stmt::size_eq_Let(e);
            let part = Box::smaller(e, Expr::size);
            literals(Box::value(e))
        },
    }
}
```

Each function has a measure, and each call has a smaller one: the callee's
measure at the arguments is less than the caller's own (Q3). The two measures
may be different expressions. The sizes of a group fit together, since the
size of a `Block` counts the `Stmt` in it. Where one function passes its whole
argument on to the other, the usual step is a measure such as `2 * n + 1` for
the first and `2 * n` for the second.

The same rule gives induction over a group. A lemma about `Expr` and a lemma
about `Stmt` that use each other are two such logic fns that return proofs.

One thing is refused that may surprise:

```proverb
#[decreases(n)]
logic fn half(n: Nat) -> Nat { .. half_le(n - 2) .. half(n - 2) .. }

#[decreases(n)]
logic fn half_le(n: Nat) -> @(half(n) <= n) { _ }     // error
```

The statement of `half_le` is about `half`, which is not defined yet when its
own body uses the lemma. Such a function returns its value with the proof, or
the lemma takes what it needs as a parameter.

Functions of a trait are not covered. An implementation's logic fns reach each
other through the trait, and the rules for that do not change.

### What it means in the core

**Types.** An inductive declaration names one or more types. Both kernels
already check several types together. For a tree with a `List` of children they
make a copy of `List` for that tree, and check the two as one block with one
induction principle. Lean's own kernel accepts several declared types in such a
block. The Rust kernel accepts one, plus the copies, and learns to start from
several.

**Order.** The elaborator declares each type after those it uses. It finds the
cycles first, and declares each as one unit. The members are ordered by path, so
moving a declaration changes nothing.

**Functions.** The kernels need nothing new. A logic fn with a measure is
recursion on a number that bounds the measure, the *fuel*
([chapter 14](../../spec/14-elaboration.md)). A cycle becomes one recursion
on one fuel, which gives all its functions together:

```text
fuel : (k : Nat) -> ((e : Expr) -> size e < k -> Nat) × ((s : Stmt) -> size s < k -> Nat)
```

`literals` is the first part at `size e + 1`, and `literals_in` the second.
`unfold!` has the same equation as today, with calls to both.

### Large groups

The core cost needs care. A block has a type for each member, and one for each
type inside each container that holds a member. A member held through
`Box`, `Option` and `Vec` adds six or seven. The copies of `Box` alone include
the claim on its memory and the full cell in it.

| Types written | Types in the block | Lean's kernel |
|---|---|---|
| 1 | 13 | 17 ms |
| 5 | 37 | 174 ms |
| 10 | 74 | 780 ms |

The Rust kernel allows 64 copies today, so ten such types would be refused. A
compiler's syntax tree has 50 to 100. Three things keep this in hand:

1. A `match` in the core uses `T.cases`, which lists the constructors of `T`
   only. The full recursor of ten types takes 74 motives and 108 cases at every
   use. RFC 0108 already needs this for a single type with a `Box` in it.
2. The Rust kernel makes a recursor's type only when a term uses it. Sizes are
   the only definitions that do.
3. The build raises the limit and first measures a generated group of 60
   types with `Box`, `Option` and `Vec` in the Rust kernel. The target is under
   50 ms, once per change to the group. If it is not met, the design of the
   block comes back to the owner before the rest is built.

### Why it is sound

No assumption is added. Each group is a declaration that the kernels check, and
they refuse the bad cases themselves. Each set of functions is reduced to a
recursion that the kernels check. The rules above only give better messages.

## Rules

| Rule | Examples |
|---|---|
| `types.group` | `litmus/types-groups/expr-and-stmt.accept.prvb`, `litmus/types-groups/across-files.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb` |
| `types.group.params` | `litmus/types-groups/generic-group.accept.prvb`, `litmus/types-groups/other-parameters.reject.prvb`, `litmus/types-groups/other-arguments.reject.prvb` |
| `types.group.snapshot` | `litmus/types-groups/expr-and-stmt.accept.prvb`, `litmus/types-groups/generic-group.accept.prvb`, `litmus/types-groups/proof-about-other-member.reject.prvb`, `litmus/types-groups/other-arguments.reject.prvb` |
| `types.group.logical` | `litmus/types-groups/logical-group.accept.prvb` |
| `types.group.size` | `litmus/types-groups/literals-of-syntax.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb` |
| `logic.fn.total.group` | `litmus/types-groups/even-and-odd.accept.prvb`, `litmus/types-groups/literals-of-syntax.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb`, `litmus/types-groups/calls-without-measure.reject.prvb`, `litmus/types-groups/calls-not-smaller.reject.prvb`, `litmus/types-groups/signature-names-member.reject.prvb` |
| `core.decl.inductive.group` | `litmus/types-groups/expr-and-stmt.accept.prvb`; what a kernel must refuse is in its own corpus |

`types.group` only says what a group is, so it has no rejected example. What
`types.group.logical` still refuses is in
`litmus/types-logical/recursive-through-logic-fn.reject.prvb`, and what a kernel
refuses is tested on the kernels' own programs, as for RFC 0108.

One decided example changes its outcome when this is built:
`litmus/types-logical/recursive-mutual.reject.prvb` (`Even` and `Odd`, each with
the other in a variant) becomes an accepted one. This PR leaves it as it is. The
build PR changes it, and needs the `expectation-change` label.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new field can join two types into one group. If it breaks a condition, facts about both stop working, and the message is at the fact. |
| Contracts, logic and proofs | Logic fns may call each other. Lemmas over a group are proved by the same rule. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. Runtime types may already contain each other, and runtime functions may already call each other. |
| Modules, compilation and caching | A group is admitted as one unit, within one package. Changing a field of one member admits the group again. Two logic fns in a cycle are elaborated together. |
| C interoperability | None. |
| Diagnostics | P0239, P0291 and P0312 gain messages that name both declarations. No new code. |
| Trust model and Lean model | No new assumption. The Rust kernel's check of inductive declarations takes several types, which is trusted code. The Lean model hands the block to Lean's kernel, and corpus programs compare the two. |

## Alternatives

**Keep refusing.** One enum for everything, with a proof field or a logic fn
that says which nodes are expressions. Each function then handles arms that
cannot happen.

**A `mutual` block,** as in Lean. It shows the reader what belongs together. It
is a second way to declare a type, Rust has none, and members could no longer be
in different files.

**One hidden enum per group,** with a tag for the member. The kernels would not
change. But `Snap<Expr>` would then be "a node with the tag `Expr`", each `match`
would have to rule out the other tags, and generic lemmas would meet that form.

**Different parameters per member.** The kernel would declare the group over
all parameters together, and each use would pass ones that do not matter. Lean
does not allow it, so the two kernels would no longer check the same thing.

**Recursion on parts, without a measure,** across a group (Q3 b). For
logical types that hold each other directly it saves the measure and the size
equations. It needs one recursor with a goal for each function, and a rule for
which function belongs to which type. It gives nothing through `Box` or `Vec`,
where the part comes from a function call and not from a `match`.

**Propositions that name each other** (Q4). A proof has no size, so induction
over them needs the previous alternative first. One proposition with an index
does the same work today
(`litmus-packages/inductive-propositions/single-family-parity.accept.json`).

## Prior art

Lean 4 declares such types in a `mutual` block, with the same parameters in
each, and proves that functions end by structure or by a measure for each
function. Rocq has `Inductive .. with ..`. Dafny lets datatypes name each other
freely. Each function has its own `decreases` clause, and a call compares the
callee's with the caller's, as here. Verus does the same for spec functions. Rust finds the
cycle by itself, which Q1 follows.

## Unresolved questions

[types-that-contain-each-other](../../issues/types-that-contain-each-other.md)
has the options for each.

| | Question | Recommended |
|---|---|---|
| Q1 | How does a program say that types belong together? | It does not |
| Q2 | May types in one group have different type parameters? | No |
| Q3 | How do logic fns that call each other show that they end? | A measure on each |
| Q4 | May declared propositions name each other too? | Later |

Order of work, once accepted, after RFC 0108 is built:

1. The Rust kernel takes a declaration with several types, with corpus programs
   compared with Lean, good ones and bad ones. The time of a group of 60 is
   measured here.
2. The type checker finds the groups and checks the conditions. The elaborator
   declares each group as one unit, and `size` follows.
3. Logic fns that call each other, first over `Nat` as `even` and `odd`.

RFC 0108's build writes its declarations as groups of one from the start, so
that step 1 does not change their form again. A measured logic fn with type
parameters, and one with an `Int` measure, are not built yet either.

What was run: [spikes/mutual-snapshots](../../spikes/mutual-snapshots/README.md),
Lean 4.36 on copies of `Box` and `Vec` written by hand. It admits the groups,
refuses four bad ones, and has the two functions with their equations. The
examples in this RFC have not run, and the Rust kernel was not tried.
