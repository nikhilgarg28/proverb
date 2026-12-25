# RFC 0145: One lifetime per `using` block

- **Status:** accepted
- **Issue:** issues/lifetimes-and-using.md
- **Supersedes:** none

## Summary

The places that one `using` block lends share one lifetime:

```proverb-loose
using<k> (limit.lend(), n.lend_mut()) as (l, mut r) {
    total = xs.iter().copied().map([l, mut r] |x| needs(&Alive<k>) {
        let n = &mut r.deref_mut();
        n += 1;
        x * l.deref()
    }).sum();
}
```

Today this block makes two lifetimes, is written `using<(j, k)>`, and the closure
needs both. A `using` block also becomes the only way to make a lifetime. The
planned functions that begin and end one by hand are dropped.

The compiler doesn't have it. Core gets one rule and no new statement, and the
trusted code in std stays as small as it is.

## Motivation

**A function that takes two references with one lifetime can't be called.**

```proverb-loose
fn add<k: Lifetime>(from: Ref<k, u32>, to: &mut RefMut<k, u32>) needs(&Alive<k>) { .. }

using (a.lend(), b.lend_mut()) as (x, mut y) {
    add(x, &mut y);     // P0200: expected `RefMut<j, u32>`, found `RefMut<k, u32>`
}
```

No rule turns a reference at one lifetime into one at another
(`life.one-lifetime`). The author of `add` can take two lifetimes, but two references
that go into one `Vec`, or come out of two arms of an `if`, need one type.

**Every lifetime is one more thing to name and pass.** A closure that uses three
lent variables needs three permissions.

**Chapter 10 plans more ways than are used.** It has rules to begin and end a
lifetime by hand, a value `Lent` that gives the place back, and methods that take a
closure. None is in std. There, `using` is already the only way.

## Design

### Why the lifetime can't come from `lend`

A lifetime has to begin after every place is held and end before the first is
released. Today each `lend` begins and ends its own. So this RFC gives the job to
the key's type. `Lifetime` says how a lifetime begins and ends, and `lend`
only says how to make a reference during one. A lent place is given back only with a
proof that the lifetime is over, and only `end` gives that proof:

```proverb-loose
impl Period for Lifetime {
    type Held<k: Lifetime> = Alive<k>;
    logic fn over(k: Lifetime) -> Prop { Dead(k) }
    trusted ".." fn begin() -> (k: Lifetime) gives(Alive<k>);
    trusted ".." fn end<k: Lifetime>() needs(Alive<k>) gives(@Dead(k));
}

impl<T: ?Discard> DuringMut for LendingMut<T> {     // `During for Lending<T>` is alike
    type Key = Lifetime;
    type Inside<k: Lifetime> = RefMut<k, T>;
    logic fn entered<k: Lifetime>(s: ModelOf<Self>, r: ModelOf<RefMut<k, T>>) -> Prop {
        r === s.value
    }
    trusted ".." fn enter<k: Lifetime>(&mut self) -> (r: RefMut<k, T>)
        needs(&Alive<k>) gives(@(r === self.value));
    fn exit<k: Lifetime>(&mut self) needs(@Dead(k)) {}
}
```

The block becomes this. Nothing in the language or in Core names a lifetime:

```proverb-loose
hold limit;  hold n;
let k = Lifetime::begin();
let l = Lending::enter<k>(limit);
let r = LendingMut::enter<k>(n);
..body..
let over: @Dead(k) = Lifetime::end<k>();
LendingMut::exit<k>(n);      // needs `over`
Lending::exit<k>(limit);
release n;  release limit;
```

Core already refuses to release a place that was entered and not exited. The exit
needs `Dead(k)`, so no place comes back while a reference to it can be read.

`return`, `break` and `?` out of the block do the last four lines too, as they do
today.

### Other scopes keep their own keys

A lock or a block of memory has a permission that is about that one place.
`MemBlock`'s key is its address. These implement `Scope` or `ScopeMut`, as today, and may
stand beside places that are lent:

```proverb-loose
using<(k, a)> (limit.lend(), n.lend_mut(), &mut page) as (l, mut r, p) { .. }
//     k: the lifetime of both lends   a: the address of `page`
```

So `using<K>` has one name for all lends together and one for each other scope.

### Only through `using`

`begin`, `end`, `enter` and `exit` are called only by `using`. This is what
`ops.using.only` says of `enter` and `exit` now. Removed from the plan are the
trusted rules *Lend* and *Reclaim*, the type `Lent`, and the methods
`shared` and `exclusive` that take a closure.

What this gives up is a loan that doesn't follow a block: a struct that owns
data together with references into it, or a loan that begins in one function
and ends in another. std has no use of either, and arenas have keys of
their own. The rules can be proposed again when a program needs them. That `begin` and `end` can't be
called by hand is a choice about the library. Soundness doesn't rest on it.

### What changes for programs

- `using<(j, k)>` over two lends becomes `using<k>`. Three examples in the repository do
  this. At least 12 others lend two places without naming the keys, and don't change.
- To give two places separate lifetimes, write two blocks, one inside the other.
  That is needed only to pass one `Alive` away by value while using the other.
- A type of the user's that implements `Scope` doesn't change. A function that is
  generic over `S: Scope` no longer takes `x.lend()`. One example and one test do that.

## Rules

| Rule | Examples |
|---|---|
| `ops.using.period` | `litmus-packages/using-period/a-period-of-its-own.accept.json`, `litmus-packages/using-period/beside-another-scope.accept.json`, `litmus-packages/using-period/lends-share-a-lifetime.accept.json`, `litmus-packages/using-period/read-while-lent.reject.json`, `litmus-packages/using-period/two-kinds-of-scope.reject.json` |
| `ops.using.period.one` | `litmus-packages/using-period/a-tuple-in-one-place.accept.json`, `litmus-packages/using-period/closure-needs-one.accept.json`, `litmus-packages/using-period/lends-share-a-lifetime.accept.json`, `litmus-packages/using-period/one-name.accept.json`, `litmus-packages/using-period/one-permission-for-both.reject.json`, `litmus-packages/using-period/permission-not-back.reject.json` |
| `ops.using.period.key` | `litmus-packages/using-period/a-name-for-each.reject.json`, `litmus-packages/using-period/beside-another-scope.accept.json`, `litmus-packages/using-period/one-name.accept.json` |
| `ops.using.period.only` | `litmus-packages/using-period/a-period-of-its-own.accept.json`, `litmus-packages/using-period/begin-by-hand.reject.json` |
| `life.block` | `litmus-packages/using-period/begin-by-hand.reject.json`, `litmus-packages/using-period/lends-share-a-lifetime.accept.json`, `litmus-packages/using-period/two-blocks.reject.json` |
| `core.check.enter.key` | `litmus-packages/using-period/lends-share-a-lifetime.accept.json`, `litmus-packages/using-period/old-value-after-the-block.reject.json`, `litmus-packages/using-period/permission-not-back.reject.json`, `litmus-packages/using-period/read-while-lent.reject.json` |

`core.check.enter.key` is a rule of Core. These source programs reach only part of it. Programs in
Core's own form come with the Lean model.

## Evidence

Nothing here is built, and the soundness argument above isn't modelled in Lean yet. On
2026-12-25 I ran today's compiler on `add` above. It is refused with
P0200, with and without names for the keys. The refusals about a permission
that is hidden or given away were run with one lent place, and today's compiler gives the errors that the
examples expect.

A separate agent reviewed the first draft. There `lend` had no exit, and Core tied
each hold to a period. The review found that a place lent with `&mut` could then be
read while it was lent, and proposed the exit with the proof, which this text has. It also
corrected three examples. It hasn't read the text since.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Three new traits in std. The language finds them as it finds `Scope`. |
| Contracts, logic and proofs | The facts about each reference are the same. |
| Ownership and permissions | One `Alive<k>` for the block in place of one for each lend. While a function has it by value, none of the references can be read. |
| Erasure and runtime behavior | None. Lifetimes have no run-time form. |
| Modules, compilation and caching | Fewer permissions to find. |
| C interoperability | None. |
| Diagnostics | `using<(j, k)>` over lends says that they share one lifetime and shows `using<k>`. |
| Trust model and Lean model | std has four trusted lending functions now, and four after. The two planned rules *Lend* and *Reclaim* are not needed. That only `enter` may use `begin_shared` was a matter of reviewing std, and is no longer, since `enter` is the trusted function. Core gets `core.check.enter.key`, in the Lean model first. |

[RFC 0133](0133-closures-with-needs.md) doesn't depend on this one. With it, a closure
that uses lent variables needs one entry.

## Alternatives

- **Lend a group, `(&limit, &mut n).lend()`.** This is what `life.lend.several` has for shared places.
  `lend` would have to be generic over how many places there are and which of them are `&mut`.
  The language has no such type parameter. The places also lie apart, so one
  reference to the group can't exist.
- **The first component makes the key and the others join it.** Smaller, but the
  order would matter. A type of the user's could stand first and hand out a permission
  whose lifetime doesn't end with the block.
- **Core ties each hold to a period.** The first draft. Two new statements in Core and a new
  condition on `release`, where the proof of `Dead(k)` needs neither.
- **`using<k>` shares and `using<(j, k)>` doesn't.** Naming a key would then change what the block does.
- **Make references convertible to a shorter lifetime.** Needs an order between lifetimes
  in types, as Rust has.
- **Keep free-form lifetimes for std only.** More trusted rules with no user.

## Prior art

- **Rust** gives several borrows one lifetime by shortening each to a common one.
- **RustBelt's** lifetime logic begins a lifetime with a token and ends it by giving up that token.
  *New* and *End* are those rules.

## Unresolved questions

The owner accepted this RFC on 2026-12-25, with a `lend` for each place
([decision](../decisions/rfc-0145-accepted.md)). The names `Period`, `During`
and `DuringMut` can still change in the build.
