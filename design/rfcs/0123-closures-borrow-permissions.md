# RFC 0123: Closures borrow the permissions their bodies need

- **Status:** proposed
- **Issue:** issues/closures-borrow-permissions.md
- **Supersedes:** none

## Summary

A closure borrows, shared and without listing them, the permissions that its
body needs and that it doesn't have itself. This adds `fn.closure.permission`
and mentions it in `fn.closure.type`. It adds no trust.

The examples in `litmus/` were run on a trial build and come out as marked.
Without the change, the first three accepted ones are refused with P0224.

## Motivation

The usual way to write a search over a slice is refused:

```proverb-loose
fn ascii(xs: &[u8]) -> bool {
    let mut ok = true;
    using xs.lend() as r { ok = r.iter().all(|x| x.get() < 128); }  // P0224
    ok
}
```

(`iter` on a slice's `Ref` is in PR #472. On `main`, a range shows the same.)
`x.get()` needs `&Alive<k>`, which the `using` block has. `all` takes a
`|&A| -> bool`, and a closure type carries no permission
(`fn.closure.type`). The same closure works in `filter`, because `filter`
takes a trait whose method has an associated `Needs`
(`fn.closure.move.needs`), and the compiler infers it from the body.

Listing the permission as a capture works today where it has a name:

```proverb-loose
fn small<k: Lifetime>(r: Ref<k, [u8]>) -> bool needs(alive: &Alive<k>) {
    r.iter().all([&alive] |x| x.get() < 128)
}
```

A `using` block doesn't name its permission, and `needs(&Abort)` doesn't
either, so there is nothing to list.

## Design

A call finds its permissions by type in the scope around it
(`fn.contract.discharge`). A call inside a closure now does the same, through
the closure:

```proverb-loose
using xs.lend() as r { ok = r.iter().all(|x| x.get() < 128); }  // borrows Alive<k>
fn check(limit: u32) -> bool needs(&Abort) {
    both([limit] |x| { assert!(x < limit); true })              // borrows Abort
}
```

- **Shared only.** The function that takes the closure may call it any number
  of times, or pass it on. A body that needs a permission by `&mut` or by
  value has to have it itself. A listed `[&mut alive]` works as it does today.
- **What the closure has itself comes first.** If a parameter, a capture or a
  local of the body has the permission's type, or a call in the body gives
  one, nothing of that type is borrowed. So `|a: Abort| ..` and
  `[&alive] |x| ..` mean what they mean today.
- **When it is borrowed.** The call that the closure is passed to borrows the
  permission, as if the function called had it in its `needs`. That call
  can't also have it by `&mut` or by value. It can have it shared, as `all`
  does for its iterator. A closure bound with `let` borrows at each of its
  calls, as it does today, and holds nothing in between. A listed `[&alive]`
  is held from where the closure is written, so listing still says more.
- **Nothing is granted.** The permission must be in scope at the call that
  borrows it. Otherwise the error is P0224, as for any call.
- **More than one of a type.** The call finds one as every call does
  (`fn.contract.find`, `fn.contract.find.choice`).
- **Closures inside closures.** Each one follows the rule. What the inner one
  borrows is a permission that a call in the outer body needs.
- **Values are still listed.** The list of captures names every local that
  the body uses, as the owner decided
  ([direct captures](../decisions/direct-captures.md)). A permission found
  by its type is not used by name. The draft of chapter 91 draws the same
  line: "ambient call requirements are separate".
- **Written contract arguments are unchanged.** `f(g) # (a, b)` passes the
  entries that the declaration of `f` shows. What `g` borrows is not one of
  them.
- **Naming it.** The owner decided that a user can name every implicit proof
  or fact ([record](../decisions/every-implicit-fact-nameable.md)). For a
  permission, naming it is `[&alive]`. In a `using` block, whose permission
  has no name, it means to call a function whose `needs` names it.

## What a signature says

`all` can end the process if the closure it is passed can, and the signature
of `all` doesn't say so. RFC 0003 already gives closures this reach: "The body
borrows permissions from where the closure was written". A function that takes
no closure keeps the guarantee it has now. For one that does, the caller
has `Abort` in its own scope, where it writes the closure. This is so today
with a listed `[&abort]`, which `all` doesn't mention either.

## Rules

| Rule | Examples |
|---|---|
| `fn.closure.permission` | `litmus/fn-closure/permission-of-a-scope.accept.prvb`, `litmus/fn-closure/permission-to-abort.accept.prvb`, `litmus/fn-closure/permission-shared-with-callee.accept.prvb`, `litmus/fn-closure/permission-at-each-call.accept.prvb`, `litmus/fn-closure/permission-of-its-own.accept.prvb`, `litmus/fn-closure/permission-missing.reject.prvb`, `litmus/fn-closure/permission-exclusive.reject.prvb`, `litmus/fn-closure/permission-exclusive-in-callee.reject.prvb`, `litmus/fn-closure/permission-moved-to-callee.reject.prvb` |
| `fn.closure.type` | `litmus/fn-closure/permission-of-a-scope.accept.prvb`, `litmus/fn-closure/permission-missing.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Closure types are written and compared as before. The traits `std::ops::InvokeV` and the others that stand for closure types get an associated `Needs`. A function that names one of them by hand, instead of writing a closure type, adds `needs(&F::Needs)`. |
| Contracts, logic and proofs | None for facts. Logic and proof lambdas borrow nothing. |
| Ownership and permissions | A shared borrow for the length of the call. |
| Erasure and runtime behavior | None: a permission has no size. |
| Modules, compilation and caching | See [Cost](#cost). |
| C interoperability | None. |
| Diagnostics | P0224 at the call or in the closure's body. No new error code. |
| Trust model and Lean model | None. Elaboration writes the borrow as an ordinary contract entry, which Core checks. |

A `move` closure passed to a trait keeps `fn.closure.move.needs`. A closure
converted to a function pointer borrows nothing, because a function pointer's
type has no place for it.

## Cost

The trial gives each generated closure trait an associated `Needs`, and each
function that takes a closure one more entry, `needs(&F::Needs)`. The function
isn't copied for this. A listed `[&alive]` does copy it today, once for each
such call.

Measured on the trial, against the same compiler without the rule:

| What | Without | With |
|---|---|---|
| Checking `std`, processor time | 46.1 s | 45.8 s |
| A program of nothing but closures (200 functions that take one, 400 calls), instructions beyond startup | 1.76 G | 3.33 G |

So `std` shows no difference, and a closure passed to a function costs about
4 M instructions more, which is about 1 ms. Half of that is Core working out
`F::Needs` again at each use. The build has to profile this and keep the
answer.

## Alternatives

- **List permissions too.** Every use of a permission in a closure is then
  visible in its list. `using` needs a way to name its permission, `needs`
  entries used in closures need names, and a permission changes from
  something found by type to something named, in closures only.
- **Give `all`, `any` and the others a trait with `Needs`, like `filter`.**
  The signature then shows that the closure may need something. The closure
  could be stored, so it could not borrow a local with `[&n]`, which `all`
  accepts today. Every library author has to choose the longer form.
- **Keep today's rule.** Such a search is a `for` loop.

## Prior art

In Koka, `all` has the type `(a -> e bool) -> e bool` for any effect `e`: the
signature shows that the closure's effects become those of the call. Here the
caller supplies the permission, so the effect is limited in the same way, but
the signature doesn't mention it. In Rust a closure captures what its body
uses, and any function may panic.

## Unresolved questions

None. The trial is on the branch `claude/closure-permissions`. It becomes the
build once the RFC is accepted.
