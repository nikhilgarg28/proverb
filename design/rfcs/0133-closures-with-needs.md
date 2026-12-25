# RFC 0133: Closures that say what they need

- **Status:** draft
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
nothing to Core. The compiler doesn't have it.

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
- A type can mention a captured value, but not a parameter: the adapter
  states what it needs once, for all elements.
- A fact goes into the capture list. It is true for as long as the closure
  lives, and `map` could not prove one for its caller.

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
body. If the permission is gone when the chain runs, the error is at the call
that runs it.

### Borrowed data

`needs` can't name a borrowed `n: u32`, because it matters which `u32` it is.
Data is lent first, and the closure owns the handle. This works today:

```proverb-loose
using<k> (limit.lend(), n.lend_mut()) as (l, mut r) {
    total = xs.iter().copied().map([l, mut r] |x| needs(&Alive<k>) {
        let n = &mut r.deref_mut();
        n += 1;
        x * l.deref()
    }).sum();
}
```

The P0211 error for `map([&mut n] ..)` will show this block with the names
filled in.

### Closures that are passed on, not stored

`all`, `any`, `for_each` and `fold` take a closure type, `|&A| -> bool`. It
says what the closure takes and returns, and has no `needs`. A closure given to them
lists the permission and holds it for the call:

```proverb-loose
r.iter().all([&Alive<k>] |x| x.get() < 128)
r.iter().filter(|x| needs(&Alive<k>) { x.get() < 128 }).count()
```

So the same test is written in two ways, depending on whether the function
stores it. This is the largest cost of the proposal. Each mistake gets an error
that shows the other form: P0211 for a listed borrow in a stored closure, and
P0224 for a `needs` where a closure type is expected.

### Threads

The owner wants a thread's first closure to declare the permissions that the thread
starts with, and starting it to need the same ones (RFC 0134, in progress). That is a `needs` block on that
closure. This RFC doesn't settle how a thread is started.

## Rules

| Rule | Examples |
|---|---|
| `syntax.closure.needs` | `litmus-packages/closure-needs/body-without-braces.reject.json`, `litmus-packages/closure-needs/needs-is-a-name.accept.json`, `litmus-packages/closure-needs/through-a-handle.accept.json` |
| `fn.closure.needs` | `litmus-packages/closure-needs/a-fact.reject.json`, `litmus-packages/closure-needs/free-between-calls.accept.json`, `litmus-packages/closure-needs/generic-forward.accept.json`, `litmus-packages/closure-needs/may-abort.accept.json`, `litmus-packages/closure-needs/missing-at-the-call.reject.json`, `litmus-packages/closure-needs/not-fungible.reject.json`, `litmus-packages/closure-needs/stored-unlisted.reject.json`, `litmus-packages/closure-needs/through-a-handle.accept.json`, `litmus-packages/closure-needs/two-entries.accept.json`, `litmus-packages/closure-needs/used-exclusively.reject.json` |
| `fn.closure.needs.about` | `litmus-packages/closure-needs/about-a-captured-value.accept.json`, `litmus-packages/closure-needs/about-a-parameter.reject.json`, `litmus-packages/closure-needs/about-changed.reject.json` |
| `fn.closure.needs.type` | `litmus-packages/closure-needs/exclusive.reject.json`, `litmus-packages/closure-needs/may-abort.accept.json`, `litmus-packages/closure-needs/through-a-handle.accept.json`, `litmus-packages/closure-needs/to-a-closure-type.reject.json`, `litmus-packages/closure-needs/two-entries.accept.json` |

`about-a-captured-value.accept.json` is accepted by the rules and can't be run
in today's form. The compiler stops with P0300 at the inferred version.

## Evidence

Nothing here is built. What the block means can be tried, because today's
compiler infers the same `Needs` from the body. On 2026-12-25 I ran the accepted examples
without their blocks and without `#`:

| Example | Result |
|---|---|
| `through-a-handle`, `may-abort`, `two-entries`, `free-between-calls`, `needs-is-a-name` | right result |
| `generic-forward`, `about-a-captured-value` | P0300, a gap in the compiler |
| `missing-at-the-call` | refused, P0224 at `it.next()` |
| `stored-unlisted` | accepted, and refused under RFC 0123 |

Such chains are as fast as Rust's when they fold: 251 ns for a `filter` over
4,096 numbers against 250 ns, when written by hand with the limit borrowed. With a handle it
is the same loop after inlining, which I haven't timed again.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None for the traits. An unnamed closure type gets its `Needs` from its header, so a caller sees it without reading the body. |
| Contracts, logic and proofs | None. Logic and proof lambdas have no `needs`. |
| Ownership and permissions | An entry is lent for a call. A closure with entries but no borrowed captures can be stored and moved. One whose types mention a `using` key can't leave that block, as today. |
| Erasure and runtime behavior | A permission has no size. An entry with run-time data is passed to each call. |
| Modules, compilation and caching | Less to infer. No new copies of functions. |
| C interoperability | None. |
| Diagnostics | P0211 and P0224 show the form to use. The current P0224 for a chain names `((), Abort)`, and should name `Abort`. |
| Trust model and Lean model | Core doesn't change. The Lean reference gets the grammar and the rule for `Needs`. |

RFC 0135, which makes `needs` behave as parameters do, applies to these blocks
as it stands. If RFC 0137 is accepted, `Abort` can be owned by a closure,
`map([Abort] ..)`, and only permissions such as `Alive<k>` need the block.

## Alternatives

- **Keep inferring it.** Nothing to build and nothing to write. A closure's
  list then doesn't show all that the closure uses, which the owner asked for.
- **`[&Alive<k>]` in a stored closure is borrowed per call.** One form for
  `all` and `filter`. `&` in a list then means two things, which the
  owner refused.
- **Extra parameters on `next`.** `next(&mut self, shared: &Self::Shared, excl:
  &mut Self::Excl)` also lets `map([&mut n] ..)` work without `using`. Every
  iterator has to write both types and both parameters.
- **A second trait for adapters whose closure borrows.** Plain iterators stay
  as they are, but a function that takes `I: Iterator` refuses such a chain.
- **Values that hold borrows**, as in Rust. Lifetimes would enter every
  signature and Core.

## Prior art

- **Verus** writes [`requires` and `ensures`](https://verus-lang.github.io/verus/guide/exec_closures.html)
  on an executable closure, between its header and its body. They are facts about the
  arguments, not permissions.
- **Rust** stores the borrow in the closure.

## Unresolved questions

1. Whether the block is worth writing, or the compiler keeps inferring it for
   closures that are stored ([issue](../../issues/stored-closures-and-permissions.md)).
   I recommend the block. It blocks the last step of RFC 0123.
2. Whether a closure with `needs` may also be passed where a closure type is expected,
   its entries then being held as if they were listed. One form would
   then work everywhere. I recommend against it at first, because `needs` would then
   sometimes hold.

Build order: the Lean reference and the compiler accept the block and check
it against the body. Then RFC 0123's last step removes the inference, and
the roughly 40 closures in tests and examples that rely on it change.
