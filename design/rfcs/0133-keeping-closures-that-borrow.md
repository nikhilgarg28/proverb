# RFC 0133: Keeping closures that borrow

- **Status:** draft
- **Issue:** issues/escaping-closures.md
- **Supersedes:** none

## Summary

```
let mut seen = 0u32;
let total = xs.iter().copied()
    .map([&mut seen] |x| { seen += 1; x * 2 })
    .sum();
```

Today this is an error (P0211). `map` returns a struct with the closure in
it, and a value can't hold a borrow. This RFC makes it work without values
that hold borrows. The struct keeps only what the closure owns. The places
that it borrows stay with the function that wrote the closure, and are passed
along with each call that needs them, as they already are when a closure is
passed on and called.

It answers [the issue on escaping closures](../../issues/escaping-closures.md)
for closures that are kept while what they borrow is still there, and is
needed before [RFC 0123](0123-closures-list-what-they-use.md) can make
closures hold the permissions that they list. The compiler doesn't have it.
What was run are programs written out by hand, listed under Evidence.

## Motivation

- A counter, a limit or a buffer that a chain uses must be lent first, with a
  `using` block around the whole chain.
- With RFC 0123, a closure that reads through a `Ref` lists `&Alive<k>`, and
  one that may abort lists `&Abort`. Both are borrows. Without this RFC,
  `xs.iter().filter([r, &Alive<k>] |x| x < r.get())` would be an error.
- `&` and `&mut` mean the same in a list as in a call
  ([decision](../decisions/captures-mean-what-arguments-mean.md)), so the
  answer can't be a different kind of borrow for closures.

## Design

### What the user of an iterator writes

Nothing new. The chain above, a `for` loop over it and `it.next()` all work.

```
let mut it = xs.iter().copied().map([&mut seen] |x| { seen += 1; x * 2 });
let first = it.next();
let early = seen;           // error: `it` borrows `seen` until it is gone
```

A value whose type contains a closure borrows what that closure lists, for as
long as the value lives. That is the rule for an alias, `let s = &mut seen;`,
and it is checked in the same way. A value like that:

- may be moved, passed to a function, returned to the function that wrote the
  closure, and put in a struct;
- may not leave the block of a variable that it borrows;
- is not `Copy` if the closure has an `&mut` entry.

### What the writer of an adapter writes

Each trait for closures, and `Iterator`, says what a value of the type
borrows: `Shared` for what it borrows by `&`, `Excl` for `&mut`. They take
the place of today's `Needs`, which is the same thing for permissions only.

```
pub struct Map<I, F> { source: I, f: F }

impl<A, B, I: Iterator<Item = A>, F: Mapper<A, Output = B>> Iterator for Map<I, F> {
    type Item = B;
    type Shared = (I::Shared, F::Shared);
    type Excl = (I::Excl, F::Excl);

    fn next(&mut self) -> Option<B> needs(&Self::Shared, &mut Self::Excl) {
        match self.source.next() {
            Some(x) => Some(self.f.map(x)),
            None => None,
        }
    }
}
```

An adapter in std says `type Needs = (I::Needs, F::Needs)` and
`needs(&Self::Needs)` today, so this is one more line and one more entry. An
iterator that borrows nothing has `type Shared = (); type Excl = ();`.
Generic code that calls `next` on an `I` declares
`needs(&I::Shared, &mut I::Excl)`, where it declares `needs(&I::Needs)` today.

### How a call finds the places

- Where the closure's type is known, the call passes the variables that the
  closure lists. The compiler has the list, so nothing is searched for.
- In generic code, `self.source.next()` takes the entry that is `I::Shared`,
  or the part of an entry that is, as it takes `I::Needs` out of
  `(I::Needs, F::Needs)` today.

`needs` entries must be `Fungible`, because the compiler may pick any value of
the type. `F::Excl` may be `u32`, which is not. The exception is safe here
because nothing is picked by its type: `F::Excl` always means what `F`
borrows, and two different closures have two different types. The alternative
without an exception is to write both as ordinary parameters:

```
fn next(&mut self, shared: &Self::Shared, excl: &mut Self::Excl) -> Option<B> {
    match self.source.next(&shared.0, &mut excl.0) {
        Some(x) => Some(self.f.map(&shared.1, &mut excl.1, x)),
        None => None,
    }
}
```

Both compile to the same program. This second form is what was run.

### Returned and stored iterators

```
fn scaled<I: Iterator<Item = u32>>(i: I, k: u32) -> Map<I, ..>   // fine: owns `k`
struct Job<I> { it: I, done: u32 }                               // fine for any `I`
fn counted(xs: Xs) -> .. { let mut n = 0; xs.map([&mut n] ..) }  // error: `n` ends here
```

A `Job` whose `it` borrows is itself a value that borrows, by the rule above.
Code that keeps a value where the compiler can't see the closure's type, such
as a new thread or a trait value, asks for `Shared = ()` and `Excl = ()`, and
so takes only iterators that borrow nothing.

### Why this is sound

Nothing new has to be trusted. A place is only ever used by a call that got it
as an argument, and Core checks those already. An iterator whose variable is
gone could not be called, because nobody could pass the place. The rule that
the value holds its places while it lives only makes the program mean what
the list says, and gives the error where the mistake is.

## Rules

The spec text and its examples follow the choice below. The rules that change
are `fn.capture.storage`, `elab.capture.environment` and
`fn.closure.second-class`.

## Evidence

Programs with `map` and `filter` written by hand in the second form. Each has
a closure with `[&mut n]` in `map` and one with `[&lim]` in `filter`.

- They give the right result in dev and release builds: pulled with `next`,
  folded, returned from a generic function, and stored in a struct.
- Run time against Rust's own iterators, 4,096 numbers, AVX2:

  | Program | Proverb | Rust |
  |---|---|---|
  | `map`, closure counts in a borrowed variable, `fold` | 421 ns | 421 ns |
  | `filter` against a borrowed limit, `fold` | 251 ns | 250 ns |
  | both, `fold` | 359 ns | 356 ns |
  | both, pulled with `next` in a loop | 4,000 ns | 3,140 ns |

  Both compilers use LLVM 23. The last row stays slow in both, because LLVM
  doesn't turn such a loop into SIMD. Why ours is slower still isn't known.

- Checking a function with such a chain costs 5.3 ms of CPU time by hand,
  against 7.8 ms for the same chain with `lend` in today's std and 6.0 ms with
  owned captures only (40 functions, best of 5). The version by hand has no
  contracts and doesn't pay for expanding the closures, so this only shows
  that the extra arguments are cheap.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Iterator` and the closure traits get `Shared` and `Excl` in place of `Needs`. Every iterator outside std must be changed once. |
| Contracts, logic and proofs | An iterator's `step` still speaks about the iterator alone. What a closure does to the places that it borrows is not known after a chain, as today for a closure passed on. |
| Ownership and permissions | A value whose type contains a borrowing closure holds the places like an alias. |
| Erasure and runtime behavior | The struct has no field for a borrow. A borrowed permission is an erased part of `Shared` and costs nothing. |
| Modules, compilation and caching | No function is copied for a closure. The type of a closure already records its list. |
| C interoperability | None. |
| Diagnostics | P0211 stays for a value that would leave the block of a variable that it borrows, and names the variable. |
| Trust model and Lean model | No new trusted rule. Core and its model don't change. |

## Alternatives

- **Values that hold borrows**, as in Rust. Every type could then have a
  lifetime, in signatures and in Core. That is the design Proverb left.
- **Lend first**, as today. It works, but the chain sits in a `using` block,
  and the program in the summary can't be written.
- **The compiler adds both types and both arguments everywhere.** Nobody
  writes them, but every generic function that takes a value has to carry
  them, whether an iterator is involved or not.

## Prior art

[Rust closures](https://doc.rust-lang.org/reference/types/closure.html) store
their borrows, and the borrow checker follows them through every type that
contains one.

## Unresolved questions

- Whether the two are entries of `needs` (recommended) or ordinary parameters.
- Build order: the closure traits have both types already. Then `Iterator` and
  std's adapters, then the rule that a value holds what its closures borrow,
  then RFC 0123's lists.
