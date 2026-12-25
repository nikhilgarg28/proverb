# RFC 0127: Types that contain each other

- **Status:** accepted
- **Issue:** issues/types-that-contain-each-other.md
- **Supersedes:** none

## Summary

Syntax trees are types that contain each other:

```proverb
enum Expr { Lit(u32), Add(Box<Expr>, Box<Expr>), Block(Box<Statement>, Box<Expr>) }
enum Statement { Skip, Let(Box<Expr>) }
```

[RFC 0108](0108-recursive-types-in-proofs.md) lets proofs see inside a type
that contains itself, and leaves these out (its Q6).
[RFC 0031](0031-recursive-logical-types.md) leaves them out for logical types.
This RFC adds both. It also lets logic fns call each other, because a function
over `Expr` needs one over `Statement` that calls it back.

The owner accepted it on 2026-12-25, with Q5 (b): the Rust kernel gets no rule
for `match`. This authorizes the rules of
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
struct Statement { line: u32, value: Option<Box<Expr>> }

fn empty(line: u32) -> (s: Statement) gives(@(s.line === line), @(s.value === None)) {
    Statement { line, value: None }
}
```

The members may be in different modules and files, in any order (Q1). RFC
0108's conditions hold for the group as they do for one type. A container
between two members may only store them, and a proof field may not be about
values that contain the struct it stands in. When one member breaks a condition, no member has
a value in proofs, because each one's value contains the others'. The message
names the member and the field.

Members have the same type parameters and pass them on unchanged (Q2):

```proverb
struct Dir<T> { tag: T, first: Option<Box<Entry<T>>> }
struct Entry<T> { tag: T, dir: Dir<T>, next: Option<Box<Entry<T>>> }   // allowed

enum Expr<A: Logical> { Lit(A), Block(Statement<A, Nat>) }                  // error
enum Statement<A: Logical, L: Logical> { Skip(L), Let(Expr<A>) }
```

A pair of an `Expr` and a `Statement` in a field is no problem: `(Expr, Statement)` and
`Option<Box<Statement>>` use members as arguments, and are not members.

A runtime struct may have logical fields, so a logical type and a runtime type
could contain each other. That stays an error. A logical type that contains
itself may not hold runtime values under RFC 0031, and a group is no different.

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
            let first = Box::smaller(s, Statement::size);
            let rest = Box::smaller(b, Expr::size);
            literals_in(Box::value(s)) + literals(Box::value(b))
        },
    }
}

#[decreases(Statement::size(s))]
logic fn literals_in(s: Snap<Statement>) -> Nat {
    match s {
        Statement::Skip => 0,
        Statement::Let(e) => {
            let whole = Statement::size_eq_Let(e);
            let part = Box::smaller(e, Expr::size);
            literals(Box::value(e))
        },
    }
}
```

Each function has a measure, and each call has a smaller one: the callee's
measure at the arguments is less than the caller's own (Q3). The two measures
may be different expressions. The sizes of a group fit together, since the
size of a `Block` counts the `Statement` in it. Where one function passes its whole
argument on to the other, the usual step is a measure such as `2 * n + 1` for
the first and `2 * n` for the second.

The same rule gives induction over a group. A lemma about `Expr` and a lemma
about `Statement` that use each other are two such logic fns that return proofs.

One thing is refused that may surprise:

```proverb
#[decreases(n)]
logic fn half(n: Nat) -> Nat { .. half_le(n - 2) .. half(n - 2) .. }

#[decreases(n)]
logic fn half_le(n: Nat) -> @(half(n) <= n) { _ }     // error
```

The statement of `half_le` is about `half`, which is not defined yet when its
own body uses the lemma. Hiding `half` in another logic fn that the statement
names does not help. Such a function returns its value with the proof, or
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
their order in a file does not matter.

**Functions.** The kernels need nothing new. A logic fn with a measure is
recursion on a number that bounds the measure, the *fuel*
([chapter 14](../../spec/14-elaboration.md)). A cycle becomes one recursion
on one fuel, which gives all its functions together:

```text
fuel : (k : Nat) -> ((e : Expr) -> size e < k -> Nat) × ((s : Statement) -> size s < k -> Nat)
```

`literals` is the first part at `size e + 1`, and `literals_in` the second.
`unfold!` gives the same kind of equation as today, with calls to both.

**Matches.** Today a `match` in logic is written with the type's induction
principle, and elaboration refuses one on a type that has a copy of a container
in its block. RFC 0108 needs such matches, and here they become large: the
induction principle takes one argument for each type of the block and each
constructor. So a `match` uses a definition for case analysis alone, `T.cases`,
whose type names only the constructors of `T` (Q5). It is defined by the
induction principle, as in Lean, and the kernel checks it as it checks any other
definition. The long list of arguments then stands once, in the definition, and
not in every `match`. The elaborator makes the definition when a program first
needs it. RFC 0108's build should use it from the start.

### Large groups

A block has the members, and a copy of each type inside each container that holds
a member. `Box` adds 4, `Option` 1 and `Vec` 7. So a member that the others hold
in all three brings 13 types to the block.

| Types written | Types in the block | Lean's kernel | Rust kernel, admission |
|---|---|---|---|
| 1 | 13 | 22 ms | not run |
| 5 | 65 | 0.7 s | 0.4 ms (75 types) |
| 7 | 91 | 1.3 s | |
| 20 | 260 | not run | 1.5 ms |
| 60 | 780 | not run | 6.4 ms |

The syntax tree of a real language has 50 to 100 types, so the last row is the
one that counts. The Rust column is from a type with that many copies, each of a
container of its own with two fields, and with the limit raised. The kernel allows
64 copies today, which six such types pass.

Admission is cheap. Every use of the induction principle is not: checking one
that has all 780 types takes 20 ms. Two things use it: the size of a member, and
its `T.cases`, which may be needed once for values and once for propositions. If
a program uses all three for all 60 types, that is 180 uses, or between three and
four seconds, once for each change to the group. This is an estimate from the
time of one use. The owner chose this cost over a new rule in the kernel.

The build keeps it down in two ways. It makes a size or a `T.cases` only for a
type whose size is named or that is matched on. And it looks for a form that
shares the work between the members. The time of a group of 60 is measured in the
first step, and the owner hears the number before the rest is built. It also
measures what a proof pays when the kernel unfolds `T.cases` at a known
constructor, which nobody has timed.

Lean's kernel is too slow for such groups. It is the reference and not part of a
build. The comparison programs have at most 5 types in a group.

### Why it is sound

No assumption is added. Each group is a declaration that the kernels check, and
they refuse the bad cases themselves. Each set of functions is reduced to a
recursion that the kernels check. The rules above only give better messages.

The Rust kernel is trusted code, and one part of it changes: its check of
inductive declarations takes several types. `T.cases` is an ordinary definition,
so a wrong one is refused and cannot prove anything false.

## Rules

| Rule | Examples |
|---|---|
| `types.group` | `litmus/types-groups/expr-and-statement.accept.prvb`, `litmus/types-groups/across-files.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb`, `litmus/types-groups/logical-through-list.accept.prvb`, `litmus/types-groups/through-associated-type.accept.prvb` |
| `types.group.params` | `litmus/types-groups/generic-group.accept.prvb`, `litmus/types-groups/other-parameters.reject.prvb`, `litmus/types-groups/other-arguments.reject.prvb` |
| `types.group.snapshot` | `litmus/types-groups/expr-and-statement.accept.prvb`, `litmus/types-groups/generic-group.accept.prvb`, `litmus/types-groups/held-in-a-group.accept.prvb`, `litmus/types-groups/through-associated-type.accept.prvb`, `litmus/types-groups/proof-about-other-member.reject.prvb`, `litmus/types-groups/proof-names-other-member.reject.prvb`, `litmus/types-groups/other-arguments.reject.prvb` |
| `types.group.logical` | `litmus/types-groups/logical-group.accept.prvb`, `litmus/types-groups/logical-through-list.accept.prvb`, `litmus/types-groups/logical-proof-about-other.reject.prvb`, `litmus/types-groups/logical-function-of-other.reject.prvb`, `litmus/types-groups/runtime-and-logical.reject.prvb` |
| `types.group.size` | `litmus/types-groups/literals-of-syntax.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb` |
| `logic.fn.total.group` | `litmus/types-groups/even-and-odd.accept.prvb`, `litmus/types-groups/literals-of-syntax.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb`, `litmus/types-groups/calls-without-measure.reject.prvb`, `litmus/types-groups/calls-not-smaller.reject.prvb`, `litmus/types-groups/calls-at-other-type.reject.prvb`, `litmus/types-groups/member-as-value.reject.prvb`, `litmus/types-groups/signature-names-member.reject.prvb`, `litmus/types-groups/signature-reaches-member.reject.prvb` |
| `core.decl.inductive.group` | `litmus/types-groups/expr-and-statement.accept.prvb`, `litmus/types-groups/held-in-a-group.accept.prvb` |
| `core.decl.inductive.cases` | `litmus/types-groups/literals-of-syntax.accept.prvb` |

`types.group` only says what a group is, and `types.group.size` what a size is,
so they have no rejected example. No program can make the compiler write a
declaration that breaks the two `core` rules. What the kernels refuse is tested
on their own programs in `litmus-chapter13`, as for RFC 0108.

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
| Diagnostics | P0239, P0291, P0312 and P0326 gain messages that name both declarations. Today every cycle of logic fns is P0326; it stays the code for the ones that remain errors, and says what is missing. No new code. |
| Trust model and Lean model | No new assumption. The Rust kernel admits several types at once, which is trusted code. It gains no other rule. The Lean model hands the block to Lean's kernel, and corpus programs compare the two. |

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

**A kernel rule for `T.cases`** (Q5 a), which this RFC first recommended. The
Rust kernel would know the type of `T.cases` and how it reduces, a part of its
rule for the induction principle. A `match` would then never cost what the group
costs. The owner preferred to trust nothing new. The rule can be added later
without changing a program or a proof, if the measured times ask for it.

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

The owner decided all five on 2026-12-25.

| | Question | Decided |
|---|---|---|
| Q1 | How does a program say that types belong together? | It does not |
| Q2 | May types in one group have different type parameters? | No |
| Q3 | How do logic fns that call each other show that they end? | A measure on each |
| Q4 | May declared propositions name each other too? | Later |
| Q5 | Where does case analysis on a type come from in the Rust kernel? | A definition by the induction principle. The RFC had recommended a rule of its own |

Order of work, after RFC 0108 is built:

1. The Rust kernel takes a declaration with several types, with corpus programs
   compared with Lean, good ones and bad ones. The elaborator defines `T.cases`.
   The time of a group of 60 is measured here.
2. The type checker finds the groups and checks the conditions. The elaborator
   declares each group as one unit, and `size` follows.
3. Logic fns that call each other, first over `Nat` as `even` and `odd`. A
   `match` on the measured value has to work first
   ([measure-on-matched-value](../../issues/measure-on-matched-value.md)), which
   RFC 0108's list example needs too. The
   proof of the equation that `unfold!` gives has to go through `T.cases` and
   through more than one recursion. Today it knows neither.

RFC 0108's build writes its declarations as groups of one from the start, so
that step 1 does not change their form again, and uses `T.cases`. A measured logic fn with type
parameters, and one with an `Int` measure, are not built yet either.

What was run: [spikes/mutual-snapshots](../../spikes/mutual-snapshots/README.md).
Lean 4.36, on copies of `Box` and `Vec` written by hand, admits the groups and
refuses four bad ones. It has the two functions as one recursion on fuel, and
proves their equations without an axiom. The Rust kernel was timed on large blocks
and not changed to take several types. The examples in this RFC
have not run. Two of their proofs were tried on today's compiler without the
cycle, on `half` and on the last step for a type with two parts, and pass.

A fresh review of the first draft found no way to prove anything false. It found
that the rules missed cycles through proof fields, associated types and
statements, and mixed groups, and that the draft gave half the size of a block.
The second draft answers its findings and has not been reviewed again, and
neither has the change of Q5 that the decision brought.
