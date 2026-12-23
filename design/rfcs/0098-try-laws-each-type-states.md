# RFC 0098: Each type states what `?` proves of it

- **Status:** proposed
- **Issue:** issues/try-laws.md
- **Supersedes:** none

## Summary

[RFC 0002](0002-try-blocks.md) gives `Try` one logic member, `view`, which
reads a value as a success or a failure, and fixes the laws of the three
runtime methods in terms of it. This RFC replaces `view` with two logic
members that each type writes itself:

- `took(s, b)`: what is known of a value `s` that `?` took apart as `b`;
- `made(b, r)`: what is known of a value `r` built from `b`.

After `let x = e?;` the program knows what the type states of the model
`before` of `e`'s value and the branch `Continue(x)`. For `Option` that is
`before === Some(x)`, so it is also known that `before` was not `None`. An
error code can say that the code was not negative, and a type with two
kinds of success can say that it was one of them.

This changes the declaration schema and laws of RFC 0002, `ops.try.fact`,
`ops.try.trait`, `ops.try.laws` and `ops.try.standard`. It reverses the
`view` half of [D80](../decisions/try-view-over-models.md), and what T3 of
[issues/try-blocks.md](../../issues/try-blocks.md) says of a snapshot view.
Syntax, targets, residuals, linear cleanup and joins stay as RFC 0002 has
them. The owner chose this form on 2026-12-23
([record](../decisions/each-type-states-what-try-proves.md)); accepting the
RFC accepts the text and rules below. PR #440 builds `try` and `?` on this
form, and its compiler gives every example below its stated verdict. No
compiler in this repository runs them until it merges.

## Motivation

The owner asked for two things: when `?` continues, the program should have
the proof that the error condition was false, and `try` should be useful for
types other than `Option` and `Result`.

`view` does the first for `Option` only through a library lemma. After
`let x = input?;` the fact is `Option::view(before) === Continue(x)`. `view`
is sealed outside its file, so to learn `before === Some(x)` a program calls
`Option::try_view(before)` and matches on what it returns.

`view` also leaves out useful types. A C-style status holds one number, and
a negative one is an error:

```proverb
pub struct Status { pub code: i32 }
```

With `Output = i32`, `view` must read `Status { code: -1 }` as a failure. But
`from_output(-1)`, the end of `try { -1 }`, builds that same struct, and its
law asks for `view(r) === Continue(-1)`. No `view` meets both laws. `Status`
can then implement `Try` only if `from_output` never returns for a negative
number, or if `Output` is a new type that carries a proof of the sign. Taking
a status apart with `?` is sound and useful without either.

## Design

### The trait

```proverb
pub enum Branch<T: ?Discard, R: ?Discard> {
    Continue(T),
    Break(R),
}

pub trait Try {
    type Output: ?Discard;
    type Residual: ?Discard;

    logic fn took(s: ModelOf<Self>, b: ModelOf<Branch<Self::Output, Self::Residual>>) -> Prop;
    logic fn made(b: ModelOf<Branch<Self::Output, Self::Residual>>, r: ModelOf<Self>) -> Prop;

    fn branch(self) -> (b: Branch<Self::Output, Self::Residual>)
        gives(@(Self::took(self, b)));
    fn from_output(x: Self::Output) -> (r: Self)
        gives(@(Self::made(Branch::Continue(x), r)));
    fn from_residual(x: Self::Residual) -> (r: Self)
        gives(@(Self::made(Branch::Break(x), r)));
}
```

The three `gives` clauses are the laws. Each implementation proves them by
ordinary checking of its method bodies, so a type cannot claim something of
`?` that its `branch` does not establish. They add no axiom.

Each contract speaks of the one call it belongs to. The trait does not relate
`took` to `made`, and does not ask that they be exclusive or cover every
value. A type that states too little gives its callers too little, which is
its own loss and never unsound: `branch` still has to prove what is stated.

### What a caller knows

An implementation writes its contracts out with `unfold!`, the restatement
that `gen.trait.contract.restate` already allows:

```proverb
impl<T: ?Discard> Try for Option<T> {
    type Output = T;
    type Residual = NoneResidual;

    logic fn took(s: ModelOf<Self>, b: ModelOf<Branch<T, NoneResidual>>) -> Prop {
        match b {
            Branch::Continue(x) => s === Some(x),
            Branch::Break(_) => s === None,
        }
    }

    logic fn made(b: ModelOf<Branch<T, NoneResidual>>, r: ModelOf<Self>) -> Prop {
        match b {
            Branch::Continue(x) => r === Some(x),
            Branch::Break(_) => r === None,
        }
    }

    fn branch(self) -> (b: Branch<T, NoneResidual>) gives(@(unfold!(Self::took(self, b)))) {
        match self {
            Some(x) => Branch::Continue(x),
            None => Branch::Break(NoneResidual {}),
        }
    }

    fn from_output(x: T) -> (r: Self) gives(@(unfold!(Self::made(Branch::Continue(x), r)))) {
        Some(x)
    }

    fn from_residual(x: NoneResidual) -> (r: Self)
        gives(@(unfold!(Self::made(Branch::Break(x), r))))
    {
        None
    }
}
```

A caller that knows the type sees the statement written out. In the
continuing arm `b` is `Continue(x)`, so the match in it is its first arm:

```proverb
fn next(input: Option<u32>) -> Option<u32> {
    let before = model!(input);
    let x = input?;
    prove!(before === Some(x));
    prove!(!(before === None));
    Some(x)
}
```

`Result` is the same with `Ok(x)` and `Err(e.error)`. No lemma is needed to
learn it, so RFC 0002's `Option::try_view` and `Result::try_view` are not
added.

`let x # known = e?;` still names the one proof `?` exposes, which is now
this fact. Without a name the fact is in scope unnamed.

The breaking path knows what `branch` gives of `Break(e)` and what
`from_residual` gives of the value it builds, so a returned failure can meet
the function's guarantee:

```proverb
fn same(input: Result<u32, u32>) -> (r: Result<u32, u32>) gives(@(r === input)) {
    let x = input?;
    Ok(x)
}
```

A caller generic over `S: Try` knows `S::took(before, Branch::Continue(x))`
by that name and cannot open it, as with any other logic member.

The two do not mix by themselves. A caller of a known type has the statement
written out, and nothing folds it back into `Status::took(..)`
(`logic.unfold.open`). So it cannot pass the fact to a generic function that
needs `S::took(..)`, or read what a generic function gives as `S::took(..)`.
A type that wants this publishes a lemma from one form to the other, proved
in its own implementation. `std` adds such lemmas for `Option` and `Result`
with the first generic function that needs them.

### Types this admits

An error code learns its sign:

```proverb
impl Try for Status {
    type Output = i32;
    type Residual = Errno;

    logic fn took(s: ModelOf<Self>, b: ModelOf<Branch<i32, Errno>>) -> Prop {
        match b {
            Branch::Continue(x) => s.code === x && x >= 0,
            Branch::Break(e) => s.code === e.code && e.code < 0,
        }
    }

    logic fn made(b: ModelOf<Branch<i32, Errno>>, r: ModelOf<Self>) -> Prop {
        match b {
            Branch::Continue(x) => r.code === x,
            Branch::Break(e) => r.code === e.code,
        }
    }
    // branch tests `self.code >= 0`; the constructors store the code
}
```

Here `try { -1 }` builds a status that `?` later reads as an error. `made`
says exactly what was built, so the program knows the code is -1. As with any
block of several exits, a `try` block with a `?` in it keeps after the block
only what every exit establishes (`ops.try.join`).

Two kinds of success:

```proverb
pub enum Load { Clean(u32), Stale(u32), Missing }

logic fn took(s: ModelOf<Load>, b: ModelOf<Branch<u32, Gone>>) -> Prop {
    match b {
        Branch::Continue(x) => s === Load::Clean(x) || s === Load::Stale(x),
        Branch::Break(_) => s === Load::Missing,
    }
}
```

### Private fields

An `unfold!` in a public signature may not show a private field (P0250). A
type that keeps its representation private states its laws through a public
logic function, such as `Status::number(s)`, and opens that function inside
its own method bodies. Its callers still learn `x >= 0`.

### What is given up

RFC 0002 derived three laws for every `Try` type: `from_output(x)` branches
to `Continue(x)`, `from_residual(r)` branches to `Break(r)`, and rebuilding a
branch keeps the view. They no longer follow from the trait, and `Status`
shows that the first is false for a type worth having. Code generic over any
`S: Try` can therefore not prove that wrapping a value and then applying `?`
returns it. Code about a known type proves it from that type's `took` and
`made`.

`view` was also a function of the value, so generic code knew that two equal
values branch alike. `took` need not determine the branch, and generic code no
longer knows this.

## Rules

| Rule | Examples |
|---|---|
| `ops.try.fact` | `litmus-packages/try-blocks/error-code.accept.json`, `litmus-packages/try-blocks/error-code-sign.reject.json`, `litmus-packages/try-blocks/two-successes.accept.json`, `litmus-packages/try-blocks/two-successes-one-named.reject.json`, `litmus-packages/try-blocks/generic-fact.accept.json`, `litmus-packages/try-blocks/failure-postcondition.accept.json`, `litmus-packages/try-blocks/failure-postcondition.reject.json` |
| `ops.try.trait` | `litmus-packages/try-blocks/error-code.accept.json`, `litmus-packages/try-blocks/two-successes.accept.json`, `litmus-packages/try-blocks/private-error-code.accept.json`, `litmus-packages/try-blocks/private-field-shown.reject.json` |
| `ops.try.laws` | `litmus-packages/try-blocks/error-code.accept.json`, `litmus-packages/try-blocks/took-not-proved.reject.json`, `litmus-packages/try-blocks/made-not-proved.reject.json`, `litmus-packages/try-blocks/took-is-not-made.reject.json` |
| `ops.try.standard` | `litmus-packages/try-blocks/success-fact.accept.json`, `litmus-packages/try-blocks/false-failure-fact.reject.json`, `litmus-packages/try-blocks/failure-postcondition.accept.json`, `litmus-packages/try-blocks/failure-postcondition.reject.json` |

RFC 0002's cases that name `view` or `try_view` are rewritten:
`success-fact`, `false-failure-fact`, both `split-proof` cases, and the five
that carry their own `Try` implementation (`custom-carrier`,
`custom-linear-output`, `wrong-branch-law`, `wrong-reconstruction-law` and
`stronger-precondition`). Which are accepted and which are rejected does not
change. The expected error text of the five rejections does: RFC 0002 wrote
it before any compiler ran them, and it is now what the compiler of PR #440
says.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Try` has two logic members of type `Prop` in place of `view`. No new feature |
| Contracts, logic and proofs | The laws are the three `gives` clauses. A known type's facts are read without a lemma. Search reads the match in `took` at `Continue(x)` under `logic.hole.fact`, since the arm is known |
| Ownership and permissions | None. Both members speak of models and grant nothing |
| Erasure and runtime behavior | None. `took` and `made` are logic and erase |
| Modules, compilation and caching | Callers use the contract as the implementation restates it. A private field cannot appear there (P0250) |
| C interoperability | An imported C status can be wrapped in a type that implements `Try` |
| Diagnostics | A law that is not proved is an unproved guarantee of the method (P0312), at the return or the `match` that needs it |
| Trust model and Lean model | No new trust. The Lean type checker reads the trait's members like any other's |

## Alternatives

In these, `Status` has `Output = i32` and `Load` has `Output = u32`, and
`from_output` returns for every value.

- **Keep `view`.** One member instead of two, and generic code keeps the
  round trip. `Status` does not fit, and `Option` needs a lemma call to learn
  `before === Some(x)`.
- **Say how to rebuild the value** (`from_branch(b)`, with `branch` giving
  `self === from_branch(b)`). One member, and `Option` learns `Some(x)`
  directly. `Status` learns nothing of the sign, and `Load` does not fit,
  because `x` does not say whether the value was `Clean` or `Stale`.
- **Rebuild, plus a proof that different branches rebuild different values.**
  Keeps the round trip for generic code. Neither `Status` nor `Load` fits.
- **`took` alone, with the constructors stating
  `took(r, Branch::Continue(x))`.** One member, and the round trip returns for
  types where `took` is exclusive. `Status` fails again: `from_output(-1)`
  would have to prove `-1 >= 0`.

## Prior art

Rust's [RFC 3058](https://rust-lang.github.io/rfcs/3058-try-trait-v2.html)
has the same three methods, and the documentation of its
[`Try`](https://doc.rust-lang.org/std/ops/trait.Try.html) asks in prose that
`from_output(x).branch()` be `Continue(x)`. Here every type proves the law it states, and the law is
the type's own. The accepted `Scope` design made the same choice: each scope
states what entering it gives.

## Unresolved questions

None beyond accepting this RFC
([issues/try-laws.md](../../issues/try-laws.md)). A separate trait for types
whose round trip holds can be added later without changing this one.

The build is PR #440. Once the owner accepts this RFC, #440 takes these examples, drops
the `unparsed` markers left on RFC 0002's cases and runs them as packages.
