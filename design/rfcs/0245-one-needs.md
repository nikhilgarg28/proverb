# RFC 0245: One `Needs` with a lifetime

- **Status:** draft
- **Issue:** issues/one-needs.md
- **Supersedes:** none

## Summary

A trait that lets each implementation choose its permissions states them in one type:

```proverb-loose
// today (RFC 0049)
type Needs = Heap;
type NeedsMut = Suspend;
fn next(&mut self) -> Option<Line> needs(&Self::Needs, &mut Self::NeedsMut);

// proposed
type Needs<'a> = (&'a Heap, &'a mut Suspend);
fn next(&mut self) -> Option<Line> needs(Self::Needs<'_>);
```

Nikhil asked for it on 2027-01-01, because references are types once [RFC 0227](0227-references-with-lifetimes.md) is built.
It would reverse one decision, that [borrowed permissions are stated in two types](../decisions/borrowed-permissions-are-stated-in-two-types.md).
The core and the trust model don't change. No program runs faster or slower for it. Accepting it authorizes the
build after references are types, so that std changes once, and the changes of examples under Interactions.

It is mostly a simpler spelling. It adds one thing to the language: a tuple of references that is given to a call is lent again, and not moved.
Nothing of it is built, and the examples are paper examples.

## Motivation

RFC 0049 has two types because a mode wasn't part of a type. The price is paid in each generic signature. Counted in today's std and
`foundation`, without comments:

| | Today | Proposed |
|---|---|---|
| Permission entries in the 321 `needs` blocks that name `NeedsMut` | 666 | 321 |
| Associated types for permissions in the 12 traits with both | 24 | 12 |
| The same in their 75 implementations | 150 | 75 |
| Bounds written `Needs = (), NeedsMut = ()` | 40, with two equalities | 40, with one |

Three signatures from std, shortened to the part that changes:

```proverb-loose
// Iterator::eq, in std/iter
needs(&Self::Needs, &J::Needs, &mut Merged<Self::NeedsMut, J::NeedsMut>)
needs(Merged<Self::Needs<'_>, J::Needs<'_>>)

// Map, in std/iter
type Needs = (I::Needs, F::Needs);  type NeedsMut = Merged<I::NeedsMut, F::NeedsMut>;
type Needs<'a> = Merged<I::Needs<'a>, F::Needs<'a>>;

// Vec's `Drop`, in std/vec
type Needs = (A::Needs, T::Needs);  type NeedsMut = Merged<(A, A::NeedsMut), T::NeedsMut>;
type Needs<'a> = Merged<(&'a mut A, A::Needs<'a>), T::Needs<'a>>;
```

The `Merged` ones gain most, 60 of the 321 blocks. They need two different ways to combine today: a tuple for what is borrowed with `&`, and `Merged` for
what is borrowed with `&mut`. With one type the author thinks about it once. The plain ones trade two short entries for one with a `<'_>`.

Twelve implementations in std have `type Needs = Alive<k>`. RFC 0227 makes those `()` in any case, and this RFC takes no credit for them.

## Design

### A group of borrows

`Borrows<'a>` is the bound for "nothing but borrows for `'a`". The compiler decides it, as it decides `Typed`. It can't be `Fungible`, the bound that `Needs` has today. `Fungible` has a law that two values of
the type have the same snapshot. The snapshot of a value that holds a `&'a mut T` contains its origin, so that two borrows are never taken for one. With both, `same(&x, &y)` would prove that two borrows are
one, and `alias!` and the final values of RFC 0227 would prove false things. What has to be `Fungible` is what each part leads to, as today. So the requirement on an entry isn't relaxed.

`'a` occurs only as the lifetime of the parts. `&'a mut Tied<'a>` is refused, because such a type can't be lent for a shorter time.

### The entry

An entry `needs(I::Needs<'_>)` means the parts, each in its mode. They are found one by one, by their types, as `perm.tuple.parts` does now. So they may come from different places:
one from the caller's own `needs`, one from a local.

In a signature the lifetime is always `'_`. A result can't name it. The first draft allowed that, and the review showed that it doesn't fit the translation below: the core's loans of an entry end with the call. A function whose result borrows from a permission names that
permission in an entry of its own, `needs(value: &'a T)`, as RFC 0227 has it. None of std's traits with both types needs more.

### Using it again

```proverb-loose
fn skip_two<I: Iterator>(it: &mut I) needs(I::Needs<'_>) {
    it.next();
    it.next();
}
```

By Rust's rules the first call would move the group, since it may hold a `&mut`. Rust lends a single `&mut` again at an argument, and not one in a tuple or in a type it
doesn't know. Here each part is lent again (`perm.borrows.again`). It is a rule for arguments and entries alike, since [an entry behaves as a parameter does](../decisions/needs-gives-are-sugar.md). So it also holds for a plain tuple of references,
where Proverb then accepts a program that Rust refuses:

```proverb-loose
let t = (a, b);      // (&u32, &mut u32)
add(t);
add(t);              // accepted here, "use of moved value" in Rust
```

This is sound because it is only short for what Rust accepts written out, `add((&*t.0, &mut *t.1))`. Each call gets new references, and `t` can't be used while they are. They are new in proofs too: what a contract says of its parameter is about them, so a
function that promises `alias!(r, t)` promises nothing about the caller's own `t`. That is so for a single `&mut` already. An unknown group counts as one exclusive borrow of everything in it.

A `let`, a field or a `return` still moves it. A group that isn't known, as `I::Needs<'_>`, can only be given to a call. That is so for `I::NeedsMut` today: a trial with a by-value
parameter of such a type gives P0263.

### `Merged` stays

A tuple `(&mut J, &mut J)` has to go on meaning two permissions, as the function may use both at once. So "one is enough" still needs a word.

`Merged` has one trap once its sides look like references. If each side were a reference of its own, each would end with a value of its own, and both would have to be what the one permission holds then. Two different numbers would be equal. So a `Merged` stays what it is in the core today: one place
with two sides, where a change of one side makes the other unknown. It is lent again as a whole.

**One part reads what the other changes.** An iterator that waits, with a closure that only asks `cancelled()` through `&Suspend`, is refused today, and stays refused. One type makes this look as if it should work, but it is a limit of the core:
a call there lends the `&` parts and the `&mut` parts side by side. Lifting it means a new rule in the core's `Merged`, which is trusted. It would only accept more programs, so it can
come later without a change to any signature. Until then the closure lists `&mut Suspend`, as now.

### `Drop`

`Gives` doesn't change: what a `drop` gives is owned. A type is `Discard` if its `Needs` has no parts and it gives `()`. The derive works out what it does today and writes one type. For a struct with a field that
reads `Journal` and one that changes it, that is `&'a mut Journal`.

### A bound on one half

Today a bound can say `NeedsMut = ()` and leave `Needs` open, so that generic code may share what the closure reads. The test `compiler/crates/testkit/tests/source-runs/slice-contracts.prvb` does that. With one type it is `where F::Needs<'_>: Copy`, since a group of `&` alone can be copied. As today, no adapter meets such a bound, because its type is a `Merged`, even of two parts that only read. A bound
`NeedsMut = Malloc` with `Needs` open, as in `litmus-packages/drop-contracts/derive-lists-a-type-once.accept.json`, has no counterpart. Such a function lists the whole `T::Needs<'_>`.

### What the compiler does

It splits the one type into the two that the core has today, and the one entry into a `&` and a `&mut` parameter. Borrowing again needs no new step, because the core lends a
borrowed parameter on at each call already. That is why nothing new has to be trusted, and no pointer more is passed.

The alternative was to make the group an ordinary value of references. Then generic code would have to borrow an unknown value again, which needs a function that the compiler writes for each implementation, or a new
rule in the core. And a reference to a permission without size would be passed as an address, where today nothing is.

## What doesn't get simpler

- The language still has to explain `Merged`.
- There is one more bound to know, `Borrows`, and `<'_>` at each use.
- `Deref` and `Index` keep `type Needs` borrowed with `&`, because one permission may serve several steps of an expression. So two forms of `Needs` remain.
- A tuple of references that is given to a call is no longer moved, also at its last use. So the callee's parameter is a new borrow, and a fact `alias!(t, s)` about the old one can't be handed along with it.
- A bound that fixes only what is borrowed with `&mut`, other than to nothing, can't be written any more.
- No program works that couldn't be written before, but for the tuple that is lent again.

I think it is still worth doing, because of the signatures that combine two parts, and because the two types were a way around a limit that goes away. If it were only for the plain
entries, I would leave it.

## Rules

The proposed text is [chapter 245](../../spec/245-proposed-one-needs.md).

| Rule | Examples |
|---|---|
| `perm.borrows` | `litmus-packages/one-needs/adapter-is-not-copy.reject.json`, `litmus-packages/one-needs/group-as-fungible.reject.json`, `litmus-packages/one-needs/lifetime-inside-a-part.reject.json`, `litmus-packages/one-needs/method-parameter-kept.reject.json`, `litmus-packages/one-needs/method-parameter-used.accept.json`, `litmus-packages/one-needs/mixed-modes.accept.json`, `litmus-packages/one-needs/only-shared-parts.accept.json`, `litmus-packages/one-needs/owned-part.reject.json`, `litmus-packages/one-needs/reader-is-copy.accept.json`, `litmus-packages/one-needs/unknown-group-for-two.reject.json` |
| `perm.borrows.entry` | `litmus-packages/one-needs/entry-with-a-mode.reject.json`, `litmus-packages/one-needs/exclusive-part-shared-held.reject.json`, `litmus-packages/one-needs/one-for-two-parts.reject.json`, `litmus-packages/one-needs/parts-from-different-places.accept.json`, `litmus-packages/one-needs/result-names-the-group.reject.json`, `litmus-packages/one-needs/unknown-group-for-two.reject.json`, `litmus-packages/one-needs/written-out.accept.json` |
| `perm.borrows.again` | `litmus-packages/one-needs/behind-a-shared-reference.reject.json`, `litmus-packages/one-needs/method-parameter-kept.reject.json`, `litmus-packages/one-needs/method-parameter-used.accept.json`, `litmus-packages/one-needs/no-alias-of-the-place.reject.json`, `litmus-packages/one-needs/parameter-used-twice.accept.json`, `litmus-packages/one-needs/result-ended-then-again.accept.json`, `litmus-packages/one-needs/result-in-use.reject.json`, `litmus-packages/one-needs/tuple-moved-by-a-let.reject.json`, `litmus-packages/one-needs/tuple-of-references-twice.accept.json`, `litmus-packages/one-needs/tuple-with-a-value-moved.reject.json`, `litmus-packages/one-needs/tuple-with-an-unknown-group.accept.json`, `litmus-packages/one-needs/unknown-group-stored.reject.json`, `litmus-packages/one-needs/used-in-a-loop.accept.json` |
| `perm.borrows.merged` | `litmus-packages/one-needs/both-sides-at-once.reject.json`, `litmus-packages/one-needs/merged-written-with-one-place.accept.json`, `litmus-packages/one-needs/one-reads-one-changes.reject.json`, `litmus-packages/one-needs/reads-beside-a-change.accept.json`, `litmus-packages/one-needs/two-parts-one-permission.accept.json` |
| `gen.trait.perm.one` | `litmus-packages/one-needs/bound-without-needs.accept.json`, `litmus-packages/one-needs/entry-left-out.reject.json`, `litmus-packages/one-needs/mixed-modes.accept.json`, `litmus-packages/one-needs/two-parts-one-permission.accept.json`, `litmus-packages/one-needs/used-in-a-loop.accept.json` |
| `fn.closure.needs.one` | `litmus-packages/one-needs/closure-by-value.reject.json`, `litmus-packages/one-needs/closure-in-two-modes.accept.json` |
| `values.drop.needs` | `litmus-packages/one-needs/derive-lists-once.accept.json`, `litmus-packages/one-needs/derive-over-a-parameter.accept.json`, `litmus-packages/one-needs/drop-in-two-modes.accept.json`, `litmus-packages/one-needs/drop-need-not-held.reject.json`, `litmus-packages/one-needs/drop-without-parts-is-discard.accept.json` |

None of the examples has been run. They wait for a parser with `'a`.

## What has been run

Two small programs, on today's compiler. It accepts a trait with `type Needs<k: Lifetime>` and generic code that borrows `&mut S::Needs<k>` twice, so an associated type with a lifetime
isn't new. It refuses a parameter that takes such a type by value (P0263). The translation itself was not tried.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Iterator`, `Allocator`, `Drop`, the traits for closures, and those of RFCs 0150 and 0151 declare one type. A new bound, `Borrows<'a>` |
| Contracts, logic and proofs | The name of an entry or of an unknown group stands for what its parts lead to, without origins. A tuple of references keeps its meaning. Contracts on the state of a permission are as before |
| Ownership and permissions | A tuple of references given to a call is borrowed again. `&Merged<..>` goes |
| Erasure and runtime behavior | None. Permissions without size pass nothing, as today |
| Modules, compilation and caching | Fewer entries to read, the same number in the core. Not measured |
| C interoperability | None |
| Diagnostics | Messages name `Needs<'_>` and the part that is missing, never the two types in the core. P0263 for a group that is stored says that it can only be given to a call. A permission that two sides want in two modes is named with both sides, and the message suggests `&mut` in the one that reads |
| Trust model and Lean model | The core and the trust model don't change. The Lean model of the type checker gets the bound, the entry and the argument that is borrowed again |

About 250 files under `litmus`, `litmus-packages`, `examples` and `packages` name `NeedsMut` today, 191 fixtures under `lean`, and about 60 files under `compiler`. They are rewritten in the build, among them decided examples, with the `expectation-change` label. Their outcomes stay, but for examples that are about
having two types, such as `litmus-packages/permission-modes/generic-omits-mut.reject.json`. A tool can do most of it: each pair becomes one entry. A `Merged` pair has to be looked at, since a tuple and a `Merged` become one.

## Alternatives

- **Leave the two types.** Nothing to build. The signatures stay as they are, and a reader of Rust has to learn why `Needs` comes in two halves when references are types.
- **One type without a lifetime**, `type Needs = (&Heap, &mut Suspend);`. Shorter, and the lifetime says something only where a result names it. But a type with a borrow in it is never written without its lifetimes (`refs.lifetime`), and Rust requires them here too.
- **Borrow again only in `needs` entries.** Closer to Rust. An entry and a parameter of one type would then behave differently.
- **Borrow again by hand**, as `n.reborrow()`. Rust libraries do this. It would stand in most loops over an iterator.
- **A group as an ordinary value.** See "What the compiler does".
- **Let the core lend a `&` part and a `&mut` part of one permission in turn.** It closes the gap above, for more to trust. Recommended as a later step, if programs ask for it.
- **Make a tuple mean what `Merged` means.** Then no function could ask for two permissions of one type.

## Prior art

Rust has associated types with lifetimes since 1.65 ([generic associated types](https://blog.rust-lang.org/2022/10/28/gats-stabilization.html)). It borrows a `&mut` argument again when the parameter's type is known to be a reference, and nothing inside a tuple or a struct. Libraries write a `reborrow` method for
that, as `Pin::as_mut` does.

## Unresolved questions

The choices are in [the issue](../../issues/one-needs.md):

1. Is a group borrowed again at each call, for arguments and entries alike? Recommended: yes. It blocks `perm.borrows.again`.
2. Does the core get a rule now for one part that reads what another changes? Recommended: no, later if needed. It blocks nothing.
3. Is the whole worth it, by the counts above? Recommended: yes, after references are types.

I chose the name `Borrows`, and that `Deref` and `Index` stay as they are, without asking.

The build, each step checked by its examples: the bound and the split of associated types; entries and parameters; borrowing again; closures and the derive; then std in one pull request, whose core is compared with the one before.
