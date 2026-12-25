# RFC 0133: Closures that say what they need

- **Status:** proposed
- **Issue:** issues/stored-closures-and-permissions.md
- **Supersedes:** none

## Summary

A closure may have a `needs` block, as a function does:

```proverb-loose
using<k> limit.lend() as r {
    n = (0u32..9).filter([r] |x| needs(&Alive<k>) { x < r.get() }).count();
}
```

The closure holds nothing for an entry. Whoever calls it supplies the entry for
that call. So `map` and `filter` can store the closure, which they can't do with
one that lists `&Alive<k>` and so holds it.

This is the step that [RFC 0123](0123-closures-list-what-they-use.md) waits for
before its lists become complete. It adds no trust, no change to `Iterator` and
nothing to Core. The same closure can be passed to `all` or `fold`, which only call
it. The compiler doesn't have any of this.

## Motivation

`filter` returns a struct with the closure inside. A struct can't hold a
borrow. RFC 0123 says that a closure lists everything it uses, and that every
borrow in the list is held while the closure lives. Together they refuse these:

```proverb-loose
(0u32..9).filter([r, &Alive<k>] |x| x < r.get())     // reads through a handle
(0u32..end).map([&Abort] |x| { assert!(x < 9); x })  // asserts
```

Without the entry in the list, both work today. The compiler finds in the body
that the closure needs the permission, makes it the closure's `Needs`, and
`map` and `filter` ask their own caller for it. Nothing in the source says so.
RFC 0123 removes that inference and has nothing to put in its place for a closure
that is stored.

## Design

### What it means

| Written | Who has the permission | When |
|---|---|---|
| `[&Alive<k>] \|x\| ..` | the closure | from where it is written until it is gone |
| `\|x\| needs(&Alive<k>) { .. }` | whoever calls the closure | during each call |

The second is what `needs` means on a function. Everything else follows:

```proverb-loose
let small = |x: u32| needs(&Abort) { assert!(x < 4); true };
exclusive();            // needs(&mut Abort): fine, `small` holds nothing
small(1);               // finds `&Abort` here
```

- An entry is of a `Fungible` type, since a call finds it by its type.
- It may have a name, `needs(a: &Abort)`, to pass it on with `#`.
- Its type can name types and `using` keys, but no parameter and no other
  variable. A permission about a captured value is left for later, because the
  closure's type would have to carry that value.
- A fact goes into the capture list, unless the trait's method already
  requires it. Then the body has it, as it has the method's parameters.

### How `map` passes it on

As it does today, and std doesn't change. The closure traits have an associated
type for it, and each adapter adds its own to its source's:

```proverb-loose
pub trait Mapper<A> {
    type Needs: ?Discard + Fungible;
    type Output;
    fn apply(&mut self, x: A) -> Self::Output needs(&Self::Needs);
}

impl<I: Iterator, F: Mapper<I::Item>> Iterator for Map<I, F> {   // shortened
    type Needs = (I::Needs, F::Needs);
    ..
}
```

The compiler sets `Needs` from the closure's block where it now sets it from the
body. If the function's bound already says what `Needs` is, the entries only have to
be found in it. A trait of the user's may also take its `Needs` by value or by `&mut`. If the permission is gone when the chain runs, the error is at the call
that runs it.

### Borrowed data

`needs` can't name a borrowed `n: u32`, because it matters which `u32` it is.
Data is lent first, and the closure owns the handle. Without the `needs` block this
runs today. Each variable that is lent has its own key:

```proverb-loose
using<(j, k)> (limit.lend(), n.lend_mut()) as (l, mut r) {
    total = xs.iter().copied().map([l, mut r] |x| needs(&Alive<j>, &Alive<k>) {
        let n = &mut r.deref_mut();
        n += 1;
        x * l.deref()
    }).sum();
}
```

The P0211 error for `map([&mut n] ..)` will show this block with the names
filled in.

### Closures that are passed on, not stored

`all`, `any`, `for_each` and `fold` take a closure type, `|&A| -> bool`, which
has no `needs`. They still accept the same closure:

```proverb-loose
let small = |x: &u32| needs(&Abort) { assert!(x < 9); x < 3 };
xs.iter().copied().all(small);
xs.iter().copied().filter(small).count();
```

The call to `all` finds `&Abort` and borrows it until `all` returns. It is as if the
caller had written `all([&small, &Abort] |x| small(x))`. The closure
itself still holds nothing. So a permission is always written with `needs`, and the capture
list is for a closure that is meant to hold one.

### Threads

The owner wants a thread's first closure to declare the permissions that the thread
starts with, and starting it to need the same ones (RFC 0134, in progress). That is a `needs` block on that
closure. This RFC doesn't settle how a thread is started.

## Rules

| Rule | Examples |
|---|---|
| `syntax.closure.needs` | `litmus-packages/closure-needs/body-without-braces.reject.json`, `litmus-packages/closure-needs/match-on-a-closure.accept.json`, `litmus-packages/closure-needs/needs-is-a-name.accept.json`, `litmus-packages/closure-needs/through-a-handle.accept.json` |
| `fn.closure.needs` | `litmus-packages/closure-needs/a-fact.reject.json`, `litmus-packages/closure-needs/free-between-calls.accept.json`, `litmus-packages/closure-needs/generic-forward.accept.json`, `litmus-packages/closure-needs/may-abort.accept.json`, `litmus-packages/closure-needs/missing-at-the-call.reject.json`, `litmus-packages/closure-needs/not-fungible.reject.json`, `litmus-packages/closure-needs/stored-unlisted.reject.json`, `litmus-packages/closure-needs/through-a-handle.accept.json`, `litmus-packages/closure-needs/two-entries.accept.json`, `litmus-packages/closure-needs/used-exclusively.reject.json` |
| `fn.closure.needs.about` | `litmus-packages/closure-needs/about-a-captured-value.reject.json`, `litmus-packages/closure-needs/about-a-parameter.reject.json`, `litmus-packages/closure-needs/key-leaves.reject.json`, `litmus-packages/closure-needs/through-a-handle.accept.json` |
| `fn.closure.needs.method` | `litmus-packages/closure-needs/fact-not-of-the-method.reject.json`, `litmus-packages/closure-needs/fact-of-the-method.accept.json` |
| `fn.closure.needs.type` | `litmus-packages/closure-needs/exclusive-by-the-trait.accept.json`, `litmus-packages/closure-needs/exclusive.reject.json`, `litmus-packages/closure-needs/may-abort.accept.json`, `litmus-packages/closure-needs/needs-given-by-bound.accept.json`, `litmus-packages/closure-needs/one-closure-two-ways.accept.json`, `litmus-packages/closure-needs/through-a-handle.accept.json`, `litmus-packages/closure-needs/two-entries.accept.json` |
| `fn.closure.needs.lent` | `litmus-packages/closure-needs/lent-while-used.reject.json`, `litmus-packages/closure-needs/one-closure-two-ways.accept.json`, `litmus-packages/closure-needs/to-a-closure-type.accept.json` |

## Evidence

Nothing here is built. What the block means can be tried, because today's
compiler infers the same `Needs` from the body. On 2026-12-25 I ran examples
without their blocks and without `#`:

| Example | Result |
|---|---|
| `through-a-handle`, `may-abort`, `two-entries`, `free-between-calls`, `needs-is-a-name`, `fact-of-the-method`, `needs-given-by-bound`, `exclusive-by-the-trait` | right result |
| `generic-forward` | P0300, a gap in the compiler |
| `to-a-closure-type` | refused today, since a closure type doesn't take what the body needs |
| `one-closure-two-ways` | refused today with P0225, as it is for a closure that needs nothing; the build has to add it |
| `missing-at-the-call` | refused, P0224 at `it.next()` |
| `stored-unlisted` | accepted, and refused under RFC 0123 |

Such chains are as fast as Rust's when they fold: 251 ns for a `filter` over
4,096 numbers against 250 ns, when written by hand with the limit borrowed. I haven't timed
the form with a handle again, nor what the block costs in compile time.

A separate agent reviewed the first draft. It found that facts of the trait's
method didn't reach the body, that a bound's `Needs` was ignored, that by-value and `&mut` were
lost, and that the example with two variables had the wrong keys. Those are fixed.
It hasn't read the text since.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None for the traits. An unnamed closure type gets its `Needs` from its header, so a caller sees its `Needs` without reading the body. The result type may still be inferred. |
| Contracts, logic and proofs | None. Logic and proof lambdas have no `needs`. |
| Ownership and permissions | An entry is lent for a call. A closure with entries but no borrowed captures can be stored and moved. One whose types mention a `using` key can't leave that block, as today. |
| Erasure and runtime behavior | A permission has no size. An entry with run-time data is passed to each call. |
| Modules, compilation and caching | Less to infer. No new copies of functions. |
| C interoperability | None. |
| Diagnostics | P0211 shows the form to use. The current P0224 for a chain names `((), Abort)`, and should name `Abort`. |
| Trust model and Lean model | Core doesn't change. The Lean reference gets the grammar and the rule for `Needs`. |

RFC 0135, which makes `needs` behave as parameters do, applies to these blocks
as it stands. If RFC 0137 is accepted, `Abort` can be owned by a closure,
`map([Abort] ..)`, and only permissions such as `Alive<k>` need the block.

## Alternatives

- **Keep inferring it.** Nothing to build and nothing to write. A closure's
  list then doesn't show all that the closure uses, which the owner asked for.
- **The same meaning, written in the list:** `[r, needs &Alive<k>] |x| x < r.get()`.
  A short body needs no braces, and one place shows all that a closure uses. It
  looks less like a function's `needs`.
- **A closure with `needs` is refused for a closure type.** The first draft said this. The
  same closure would then be written in two ways, for `all` and for `filter`.
- **A permission as an ordinary parameter,** `|x, _: &Alive<k>|`. The closure traits would
  change, and a closure that needs nothing would have to write `|x, _|`.
- **A struct written by hand** that implements `Mapper`. Works today, in about
  six lines per closure.
- **`[&Alive<k>]` in a stored closure is borrowed per call.** `&` in a list then means two things, which the
  owner refused.
- **Extra parameters on `next`.** `next(&mut self, shared: &Self::Shared, excl:
  &mut Self::Excl)` also lets `map([&mut n] ..)` work without `using`. Every
  iterator has to write both types and both parameters.
- **A second trait for adapters whose closure borrows.** Plain iterators stay
  as they are, but a function that takes `I: Iterator` refuses such a chain.
- **Values that hold borrows**, as in Rust, perhaps only inside one block. This is the only one that gives
  `map([&mut n] ..)` with no other change for users. It is also much the largest:
  generic code and Core would have to track what each value borrows.

## Prior art

- **Verus** writes [`requires` and `ensures`](https://verus-lang.github.io/verus/guide/exec_closures.html)
  on an executable closure, between its header and its body. They are facts about the
  arguments, not permissions.
- **Rust** stores the borrow in the closure.

## Unresolved questions

1. Whether the block is worth writing, or the compiler keeps inferring it for
   closures that are stored ([issue](../../issues/stored-closures-and-permissions.md)).
   I recommend the block. It blocks the last step of RFC 0123.
2. Whether it is written after the parameters or in the list. I recommend
   after the parameters, because that is where a function has it.

Build order: the Lean reference and the compiler accept the block and check
it against the body. Then RFC 0123's last step removes the inference, and
the roughly 40 closures in tests and examples that rely on it change.
