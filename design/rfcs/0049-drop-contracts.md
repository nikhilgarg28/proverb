# RFC 0049: Borrowed permissions in two modes, and `drop` with a contract

- **Status:** accepted
- **Issue:** issues/drop-needs-and-gives.md
- **Supersedes:** none

## Summary

`drop` gets a contract. It may borrow permissions, and it may give some back. A value is then dropped only
where its `drop` can be called:

```proverb-loose
fn save(path: &str, bytes: &[u8]) -> Result<(), IoError> needs(&Fs, &mut Suspend) {
    let f = File::create(path)?;
    f.write_all(bytes)?;          // `f` is dropped on this path
    Ok(())                        // and on this one
}

fn sneaky(f: File) {}             // error: `f` is dropped here and its `drop` needs `&mut Suspend`
```

With that, `Vec` and `Box` clean up after themselves. `drop` borrows their allocator:

```proverb-loose
fn count<k: ArenaKey>() -> usize needs(&Heap, &mut Arena<k, Malloc>) {
    let mut v: Vec<u32, Arena<k, Malloc>> = Vec::new();
    ..
    v.len()                       // `v` gives its block back to the arena here
}
```

Four changes lead there:

1. A `&mut` tuple of permissions in a `needs` block may be found from separate permissions, one for each part.
2. A trait whose method borrows permissions that the implementation chooses states them in two associated types: `Needs` for what is borrowed with `&` and `NeedsMut` for what is borrowed with `&mut`. `Iterator`, `Allocator` and the traits for closures do.
3. `Merged<A, B>` in a `needs` block asks for what `A` needs and for what `B` needs, though not both at once. So one permission is enough where both name the same.
4. `Drop` states `Needs`, `NeedsMut` and `Gives`. A type is `Discard`, so that any code may let its values go, exactly when its `drop` needs nothing and gives nothing.

This is a proposal for the specification. Nothing of it is built, and every example is a paper example. Accepting
it authorizes the build and the expectation changes listed under Interactions. It adds no trust.

## Motivation

Today `drop` is `fn drop(&mut self)`. A signature says what a function may do to the world, but `drop` is the one function that is called without being
written, and it can say nothing. So whatever cleans up with the help of something else is linear, and is ended by hand on every path:

- **`Vec` and `Box`** need their allocator to free their block. Today each ends with `clear` and `deinit`, also before every `return` and every `?`.
- **A file or a socket** has to be closed, and closing may wait. With fibers that needs `&mut Suspend` ([RFC 0150](https://github.com/nikhilgarg28/proverb/pull/824), accepted).
- **A value that borrows**, such as an iterator of a Rust library, reads through its borrows when it is dropped. It has to be dropped while they are alive, and nothing can say so.
- **A guard** should give back the permission that it holds.

Rust has two answers to the first, and none to the second. A container stores its allocator, or a pointer to it, in every value. And `drop` can't be `async`, so a
destructor that has to wait blocks its thread or hands the work to someone else.

## Design

### A `&mut` tuple from its parts

```proverb-loose
fn both() needs(&mut (Journal, Cache)) { .. }

fn client() needs(&mut Journal, &mut Cache) { both(); }     // finds each by its type
```

Until now `&mut (Journal, Cache)` had to be one place of that tuple type (`perm.tuple.mut`). The core has places made of several
places, so this limit has no reason any more. Each part is found by its type, and by a permission of its own: `&mut (Journal, Journal)` needs two journals, because the function may use both at once.

An adapter over two things that need nothing has `type Needs = ((), ());`. Such an entry has no parts, so it asks for nothing and a call leaves it out. `((), ())` and `()` are still two types. If they were one,
`(A, (B, C))` and `(A, B, C)` would have to be one too, and `p.1` would mean two things.

### Two types for two modes

```proverb-loose
trait Iterator {
    type Item;
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn next(&mut self) -> Option<Item> needs(&Needs, &mut NeedsMut);
}

fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs, &mut I::NeedsMut) { .. }
```

`Iterator` and the traits for closures have only `Needs` today, borrowed with `&`. So an iterator can't use a permission that it has to change, such as `Suspend`. A
mode is not part of a type, so one associated type can't say "this one with `&`, that one with `&mut`". Two can. Every trait of this kind has the same two.

### What an allocator needs itself

`Allocator` is such a trait too. `Malloc` needs nothing beside itself, and neither does an arena over it. But an allocator may share its source of memory with others, or wait for a lock. Today it can't say so, because `alloc` has one contract for all of them:

```proverb-loose
// Lends at most 4096 bytes at a time, from an arena that others use too.
impl<k: ArenaKey> Allocator for Small<k> {
    type Needs = ();
    type NeedsMut = Arena<k, Malloc>;
    ..
}

fn close<k: ArenaKey>(v: Vec<u8, Small<k>>) needs(&mut Small<k>, &mut Arena<k, Malloc>) {}
```

Code that is generic over allocators passes these on:

```proverb-loose
fn close_any<A: ?Discard + Allocator>(v: Vec<u8, A>) needs(&mut A, &A::Needs, &mut A::NeedsMut) {}
```

That is the price: two more entries in each such function, about 17 of them in std today. Code that names its allocator writes nothing new. A function that is meant only for allocators without needs says `A: ?Discard + Allocator<Needs = (), NeedsMut = ()>` and keeps the one entry.

[RFC 0152](0152-arenas-over-any-allocator.md) let an arena own the allocator of its pages, because a trait that names an inner allocator would cost every generic function one entry more for each arena inside an arena. With these two types it is two entries at any depth, since each allocator names what the one behind it needs. An arena still owns its pages' allocator. That saves its callers an entry, and
its pages are its own. What RFC 0152 left for later, an allocator that borrows the one behind it, can now be written.

### `Merged`: one permission for two parts

Take a vector of vectors in one arena. Each inner vector needs `&mut Arena<k, Malloc>` to free its block, and so does the outer one. With a tuple the caller would have to lend two arenas, and there is only one. The same happens to a `map` over an iterator that
waits, with a closure type that waits: both need the one `&mut Suspend` that a thread has.

But a `drop` uses its parts one after the other, and so does `map`. `Merged` says that:

```proverb-loose
impl<T: ?Discard + Drop<Gives = ()>, A: ?Discard + Allocator> Drop for Vec<T, A> {
    type Needs = (A::Needs, T::Needs);
    type NeedsMut = Merged<(A, A::NeedsMut), T::NeedsMut>;
    ..
}

impl<I: Iterator, F: Mapper<I::Item>> Iterator for Map<I, F> {
    type Needs = (I::Needs, F::Needs);
    type NeedsMut = Merged<I::NeedsMut, F::NeedsMut>;
    ..
}
```

- **The caller** has to have what each side needs. The compiler looks for the two sides separately, so it may find the same permission for both. Nothing is written at the call.
- **The body** may use one side at a time. A call that needs parts of both sides at once is refused, since they may be the same permission. Once one side has been written or lent with `&mut`, what was known about the other is forgotten.

```proverb-loose
fn each<A: ?Discard + Fungible, B: ?Discard + Fungible>(..) needs(m: &mut Merged<A, B>) {
    first() # (&mut m.left);      // `A`
    second() # (&mut m.right);    // `B`, maybe the same permission
}
```

`Merged` is a type of its own. It is not a tuple with the doubles taken out, although that is what it means to a caller. Whether two sides name the same permission can't always be told: `Arena<k, Malloc>` and `Arena<j, Malloc>` are one type if `k` and `j` are equal, which may take a proof, and `k` and `j` don't exist at run time. So the compiler couldn't say how many pointers
to pass. With `Merged` it always passes one for each part of each side, and two of them may be equal. An empty side passes nothing.

The price is that the backends may not assume that these pointers differ.

`Merged` differs from other types of an entry in one more way: there is no value of it, since it only says how two borrows are found. So it is an unsized type, as `str` is. A parameter may borrow a `Merged`, but nothing holds one, and it isn't given for an ordinary type parameter. The same goes for `T::NeedsMut` in generic code, which may be a `Merged`: it can be lent on, and not moved.

### What `Merged` doesn't cover

**A closure for a closure type.** If the iterator waits and the closure does too, `for_each` is refused and a loop is not:

```proverb-loose
rows.for_each([&mut sink] |row| needs(&mut Suspend) { sink.write_row(row); });   // error: `Suspend` is needed twice

for row in rows { sink.write_row(row); }                                         // fine
```

The parameter of `for_each` has the type `|Item|`, which says nothing about permissions (RFC 0133). So the call has to lend the closure what it needs for as long as `for_each` runs. That can't be relaxed for one function without a word in its type: a function with such a parameter may also call it in a lock block, and
there the closure must not have `Suspend`.

`map` can do it, because its parameter is a type `F: Mapper` with an `F::NeedsMut` that a signature can name. `for_each` could take one as well. But such a closure is a value that may be stored, so it can't hold a borrow like `[&mut sink]`, and that is what most uses of `for_each` have. The loop does the same work and needs
no closure, so `for_each` stays as it is, and the error points to the loop.

**`&` in one part and `&mut` in the other.** Generic code can't combine these, since `Needs` and `NeedsMut` are lent together. A type that knows its parts lists the permission in `NeedsMut` only, and the derive below does so too. A closure can do the same. One that only asks whether it was cancelled goes with an iterator that waits if it is
written with `&mut`:

```proverb-loose
rows.map(|row| needs(&mut Suspend) { if cancelled() { None } else { Some(row) } })   // `cancelled` borrows `&Suspend`
```

### `drop` with a contract

```proverb-loose
trait Drop {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}

impl Drop for File {
    type Needs = ();
    type NeedsMut = Suspend;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { close(self.fd) }
}
```

- **A drop is checked as the call it is**, at the point where it happens: the end of a scope, a `return` or `?`, a temporary, or the old value of a place that is assigned. The error names the value, the point and what is missing.
- **What it gives enters scope there.** If that is linear, it has to be used. So a guard's `drop` may give back what the function then gives to its caller.
- **What a function gives serves its drops first.** `fn end(a: Arena<k, Malloc>, v: Vec<u8, Arena<k, Malloc>>) gives(Arena<k, Malloc>) {}` drops `v` with the help of `a`, and then gives `a` to its caller.
- **Order.** Values are dropped newest first, as today. Permissions have no value at run time and aren't part of that order. They stay until all values of the scope are gone, so a permission that is declared after a value is still there for its `drop`.
- **A `using` block** ends after its locals are dropped, so they can still use the permission that the block holds. A value that borrows from the lent place is dropped while the loan lasts. In the block of a group of fibers they are dropped while the fibers still run. If a `drop` waits for a fiber that ends only when the
  group cancels it, the value has to be declared before the block. RFC 0150 has an example.
- **A type with a `drop` that you write** is dropped as a whole, so it isn't taken apart, as today. In generic code this holds where the `drop` applies. `Vec` has one for elements that can be dropped. A function for all `T: ?Discard`, such as `deinit`, can't use it, and so it may take the vector apart.
- **`drop` is not called by name.** `x.drop()` would leave `x` to be dropped again. `std::mem::drop(x)` takes the value.
- **A `drop` that waits** lists `&mut Suspend`. So a value with such a `drop` can't be let go inside a lock block, which holds `Suspend`. Where cleanup can fail in a way that matters, `drop` is still the wrong place, because it can't report anything. A buffered writer in std is linear and is ended with `w.finish()?`. In a fiber that was cancelled, a wait in a `drop` reports that at once, like any other. Closing a file or a connection is not such a wait: it is always done, and the `drop` returns after it. It doesn't say whether all that was written before has arrived. Who has to know calls `f.close()?`, which closes the file too and gives the system's answer (RFC 0151, proposed).

### Which values any code may let go

`fn first<T>(a: T, b: T) -> T { a }` drops `b`, and its signature says nothing about it. An unmarked `T` stands for a `Discard` type, which may be dropped anywhere. Until now
a type that implements `Drop` is `Discard`. With needs that can't stay so. There are three cases:

| A value of the type | When | In generic code |
|---|---|---|
| may be dropped anywhere: it is `Discard` | it has no `Drop`, or one that needs and gives nothing | `T` |
| may be dropped where its needs are met | any other `Drop` | `T: ?Discard + Drop`, with `needs(&T::Needs, &mut T::NeedsMut)` |
| must be used up: it is linear | it is declared `!Discard`, or holds something that can't be dropped | `T: ?Discard` |

The rule is the same for every allocator. `Malloc` is no exception, although anyone may make one. So `first` takes no `Vec`. A function that is meant for containers too says so:

```proverb-loose
fn first<T: ?Discard + Drop<Gives = ()>>(a: T, b: T) -> T needs(&T::Needs, &mut T::NeedsMut) { a }
```

Every `Discard` type has the bound `Drop<Gives = ()>`, and its needs are empty. So this version also takes all that the short one does, and costs its callers nothing.

### Structs, enums, tuples and closures

A struct or enum with a field that isn't `Discard` says what it is, as today: it declares `!Discard`, writes its `Drop`, or derives it. The derive is new. It asks the compiler for a `drop` that drops the fields and does nothing else:

```proverb-loose
#[derive(Drop)]
struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }

fn cut(t: Tree) needs(&mut Malloc) {}
```

Fields are dropped one after the other, so the derive joins what they need with `Merged` and lists each permission type once, with `&mut` if any field needs it so. One `&mut Malloc` is enough for all of `Tree`. A type that contains itself works too, because what the inner values need is what the outer one already has.

Such a value can still be taken apart, because its `drop` does nothing that dropping the parts wouldn't. That matters, since `Option` and `Result` derive `Drop`:

```proverb-loose
match m { Some(v) => v, None => other }     // m: Option<Vec<u8, Malloc>>
let (v, n) = pair;                          // pair: (Vec<u8, Malloc>, u32)
```

A type whose fields aren't `Discard` doesn't get a `drop` without saying so. Once it derives one, a change of a private field can change what it takes to drop the type. An author who wants to fix that writes the `Drop`.

A tuple, an array and a closure have no declaration, and nothing in them is hidden. So the compiler supplies for them what the derive would. A `(Vec<u8, Malloc>, u32)` or a closure that has captured a `Vec` is dropped where `&mut Malloc` is. A boxed trait value, `Any<|S: Show| -> Box<S, Malloc>>`, is dropped there too. It is linear if what its `drop` needs depends on the hidden type, or on a lifetime that it hides.

This derive is done by the compiler, as those of `Copy` and `!Discard` are, and not by a macro. A macro sees how a field's type is written. It can't see what that type's `drop` needs, or that two types contain each other.

An implementation may ask of a parameter that its `drop` gives nothing, as the one for `Vec` does. It may ask for nothing else that the type doesn't, so that whether a value may be let go doesn't hang on something unrelated. The instances that `Gives = ()` passes by are linear, whatever their fields are:
a `Vec` of linear values has to be emptied, and a `drop` that a type declares is never skipped without a word.

### `Vec` and `Box`

`drop` lets the elements go, the last one first, and then frees the block:

```proverb-loose
fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
    while let Some(x) = self.pop() {}     // the element's drop: `NeedsMut` of `T`
    ..                                    // the block goes back to `A`, as in `deinit`
}
```

- **Overwriting needs the allocator too.** `v = other;` drops the old `v`. The error names the allocator and that line.
- **`deinit` stays**, for vectors of linear values and for proofs. A `drop` says nothing about the state in which it leaves the allocator. So after it a program that ends an arena asks `arena.is_unused()`, or ends its vectors with `deinit`, which says more.
- **An arena can't end too early.** `arena.finish()` takes the arena, so a vector that lives longer can't be dropped, and that is an error at compile time.
- **`Heap` isn't needed**, since nothing is allocated.

A program that forgets a `Vec` is refused today. Many of them will compile, because the forgotten vector is now freed. The build changes those examples with the `expectation-change` label.

## Rules

The proposed text is [chapter 49](../../spec/49-proposed-drop-contracts.md).

| Rule | Examples |
|---|---|
| `perm.tuple.parts` | `litmus-packages/drop-contracts/unmarked-parameter-needs-nothing.accept.json`, `litmus-packages/permission-modes/adapter-parts-collide.reject.json`, `litmus-packages/permission-modes/mut-tuple-abstract-forwarded.accept.json`, `litmus-packages/permission-modes/mut-tuple-from-parts.accept.json`, `litmus-packages/permission-modes/mut-tuple-one-for-two.reject.json`, `litmus-packages/permission-modes/nested-empty-tuple-asks-nothing.accept.json`, `litmus-packages/permission-modes/nested-empty-tuple-is-not-unit.reject.json`, `litmus-packages/permission-modes/shared-and-mut-collide.reject.json`, `litmus-packages/permission-modes/tuples-of-other-parts.reject.json` |
| `perm.merged` | `litmus-packages/drop-contracts/allocator-and-its-source-in-one-vector.accept.json`, `litmus-packages/drop-contracts/arena-vectors-in-a-vector.accept.json`, `litmus-packages/drop-contracts/derive-other-type-fields.accept.json`, `litmus-packages/drop-contracts/derive-part-of-the-others-needs.accept.json`, `litmus-packages/drop-contracts/recursive-written-drop.accept.json`, `litmus-packages/permission-modes/adapter-parts-share.accept.json`, `litmus-packages/permission-modes/closure-reads-what-the-iterator-changes.accept.json`, `litmus-packages/permission-modes/closure-shares-what-the-iterator-changes.reject.json`, `litmus-packages/permission-modes/merged-as-type-argument.reject.json`, `litmus-packages/permission-modes/merged-both-needed.reject.json`, `litmus-packages/permission-modes/merged-both-sides-at-once.reject.json`, `litmus-packages/permission-modes/merged-by-value.reject.json`, `litmus-packages/permission-modes/merged-fact-kept.accept.json`, `litmus-packages/permission-modes/merged-fact-lost-at-a-join.reject.json`, `litmus-packages/permission-modes/merged-fact-lost.reject.json`, `litmus-packages/permission-modes/merged-field.reject.json`, `litmus-packages/permission-modes/merged-first-side-lacks-a-part.accept.json`, `litmus-packages/permission-modes/merged-held-outside-too.accept.json`, `litmus-packages/permission-modes/merged-lent-on.accept.json`, `litmus-packages/permission-modes/merged-one-for-two.accept.json`, `litmus-packages/permission-modes/merged-one-side-at-a-time.accept.json`, `litmus-packages/permission-modes/merged-parameter.accept.json`, `litmus-packages/permission-modes/merged-parts-of-one-side.accept.json`, `litmus-packages/permission-modes/merged-serves-one-other-entry.reject.json`, `litmus-packages/permission-modes/merged-shared-both.accept.json`, `litmus-packages/permission-modes/merged-two-of-one-side.reject.json`, `litmus-packages/permission-modes/merged-with-nothing.accept.json`, `litmus-packages/permission-modes/merged-written-out.accept.json`, `litmus-packages/permission-modes/needs-mut-as-type-argument.reject.json`, `litmus-packages/permission-modes/needs-mut-by-value.reject.json` |
| `core.check.merged` | `litmus-packages/permission-modes/merged-both-sides-at-once.reject.json`, `litmus-packages/permission-modes/merged-fact-kept.accept.json`, `litmus-packages/permission-modes/merged-fact-lost-at-a-join.reject.json`, `litmus-packages/permission-modes/merged-fact-lost.reject.json`, `litmus-packages/permission-modes/merged-lent-on.accept.json`, `litmus-packages/permission-modes/merged-one-for-two.accept.json`, `litmus-packages/permission-modes/merged-one-side-at-a-time.accept.json`, `litmus-packages/permission-modes/merged-parameter.accept.json` |
| `gen.trait.perm.modes` | `litmus-packages/permission-modes/adapter-parts-collide.reject.json`, `litmus-packages/permission-modes/adapter-parts-share.accept.json`, `litmus-packages/permission-modes/closure-borrows-mut.accept.json`, `litmus-packages/permission-modes/closure-reads-what-the-iterator-changes.accept.json`, `litmus-packages/permission-modes/closure-shares-what-the-iterator-changes.reject.json`, `litmus-packages/permission-modes/for-each-and-iterator-one-permission.reject.json`, `litmus-packages/permission-modes/generic-omits-mut.reject.json`, `litmus-packages/permission-modes/impl-omits-entry.reject.json`, `litmus-packages/permission-modes/iterator-mutates.accept.json`, `litmus-packages/permission-modes/loop-and-iterator-one-permission.accept.json`, `litmus-packages/permission-modes/needs-mut-as-type-argument.reject.json`, `litmus-packages/permission-modes/needs-mut-by-value.reject.json` |
| `values.drop.contract` | `litmus-packages/drop-contracts/drop-by-name.reject.json`, `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/gives-not-restated.reject.json`, `litmus-packages/drop-contracts/mut-need-held.accept.json`, `litmus-packages/drop-contracts/not-taken-apart-where-the-drop-applies.reject.json`, `litmus-packages/drop-contracts/own-drop-taken-apart.reject.json`, `litmus-packages/drop-contracts/rest-of-an-open-value.reject.json`, `litmus-packages/drop-contracts/supplied-drop-taken-apart.accept.json`, `litmus-packages/drop-contracts/taken-apart-where-no-drop-applies.accept.json` |
| `values.drop.call` | `litmus-packages/drop-contracts/closure-capture-not-held.reject.json`, `litmus-packages/drop-contracts/derive-shared-and-mut.accept.json`, `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/generic-gives-abandoned.reject.json`, `litmus-packages/drop-contracts/guard-gives.accept.json`, `litmus-packages/drop-contracts/lifetime-ended.reject.json`, `litmus-packages/drop-contracts/linear-gives-abandoned.reject.json`, `litmus-packages/drop-contracts/mut-need-held.accept.json`, `litmus-packages/drop-contracts/mut-need-shared-held.reject.json`, `litmus-packages/drop-contracts/need-given-away.reject.json`, `litmus-packages/drop-contracts/need-not-held.reject.json`, `litmus-packages/drop-contracts/overwrite-needs.reject.json`, `litmus-packages/drop-contracts/rest-of-an-open-value.reject.json`, `litmus-packages/drop-contracts/tuple-dropped.accept.json`, `litmus/allocator/box-drop-without-arena.reject.prvb`, `litmus/mem-containers/vec-dropped-at-the-end.accept.prvb` |
| `values.drop.order` | `litmus-packages/drop-contracts/arena-gone.reject.json`, `litmus-packages/drop-contracts/given-permission-serves-the-drops.accept.json`, `litmus-packages/drop-contracts/need-given-away.reject.json`, `litmus-packages/drop-contracts/permission-bound-later.accept.json`, `litmus-packages/drop-contracts/using-block-local.accept.json` |
| `values.drop.before-gives` | `litmus-packages/drop-contracts/given-permission-changed-by-a-drop.reject.json`, `litmus-packages/drop-contracts/given-permission-serves-the-drops.accept.json`, `litmus-packages/drop-contracts/guard-gives.accept.json` |
| `values.drop.discard` | `litmus-packages/drop-contracts/arena-vector-as-discard.reject.json`, `litmus-packages/drop-contracts/closure-capture-not-held.reject.json`, `litmus-packages/drop-contracts/closure-dropped.accept.json`, `litmus-packages/drop-contracts/discard-meets-drop-bound.accept.json`, `litmus-packages/drop-contracts/empty-drop-is-discard.accept.json`, `litmus-packages/drop-contracts/file-as-discard-argument.reject.json`, `litmus-packages/drop-contracts/instance-passed-by-is-linear.reject.json`, `litmus-packages/drop-contracts/malloc-vector-as-discard.reject.json`, `litmus-packages/drop-contracts/trait-value-dropped.accept.json`, `litmus-packages/drop-contracts/trait-value-hidden-lifetime.reject.json`, `litmus-packages/drop-contracts/trait-value-hidden-needs.reject.json`, `litmus-packages/drop-contracts/tuple-dropped.accept.json`, `litmus-packages/drop-contracts/tuple-of-file.reject.json`, `litmus-packages/drop-contracts/tuple-of-linear.reject.json`, `litmus-packages/drop-contracts/unmarked-parameter-needs-nothing.accept.json` |
| `values.drop.fields` | `litmus-packages/drop-contracts/enum-own-drop.accept.json`, `litmus-packages/drop-contracts/field-not-declared.reject.json`, `litmus-packages/drop-contracts/recursive-written-drop.accept.json`, `litmus-packages/drop-contracts/written-drop-covers-field.accept.json`, `litmus-packages/drop-contracts/written-drop-misses-field.reject.json` |
| `values.drop.derive` | `litmus-packages/drop-contracts/derive-forwards-mut.accept.json`, `litmus-packages/drop-contracts/derive-linear-field.reject.json`, `litmus-packages/drop-contracts/derive-linear-gives.reject.json`, `litmus-packages/drop-contracts/derive-lists-a-type-once.accept.json`, `litmus-packages/drop-contracts/derive-mutually-recursive.accept.json`, `litmus-packages/drop-contracts/derive-needs-name-a-field.reject.json`, `litmus-packages/drop-contracts/derive-other-type-fields.accept.json`, `litmus-packages/drop-contracts/derive-over-an-arena.accept.json`, `litmus-packages/drop-contracts/derive-part-of-the-others-needs.accept.json`, `litmus-packages/drop-contracts/derive-recursive.accept.json`, `litmus-packages/drop-contracts/derive-same-type-fields.accept.json`, `litmus-packages/drop-contracts/derive-shared-and-mut.accept.json`, `litmus-packages/drop-contracts/derived-option.accept.json` |
| `values.drop.param` | `litmus-packages/drop-contracts/conditional-impl-linear.reject.json`, `litmus-packages/drop-contracts/generic-drop-bound.accept.json`, `litmus-packages/drop-contracts/generic-without-needs.reject.json`, `litmus-packages/drop-contracts/impl-adds-other-bound.reject.json`, `litmus-packages/drop-contracts/impl-bound-equality.reject.json`, `litmus-packages/drop-contracts/instance-passed-by-is-linear.reject.json`, `litmus-packages/drop-contracts/not-taken-apart-where-the-drop-applies.reject.json`, `litmus-packages/drop-contracts/taken-apart-where-no-drop-applies.accept.json`, `litmus-packages/drop-contracts/vector-over-any-allocator.accept.json` |
| `mem.alloc.needs` | `litmus-packages/drop-contracts/allocator-and-its-source-in-one-vector.accept.json`, `litmus-packages/drop-contracts/allocator-shares-an-arena.accept.json`, `litmus-packages/drop-contracts/allocator-without-what-it-needs.reject.json`, `litmus-packages/drop-contracts/generic-allocator-needs-left-out.reject.json`, `litmus-packages/drop-contracts/generic-allocator-without-needs.accept.json`, `litmus-packages/drop-contracts/generic-allocator.accept.json` |
| `mem.containers.drop` | `litmus-packages/drop-contracts/allocator-and-its-source-in-one-vector.accept.json`, `litmus-packages/drop-contracts/allocator-shares-an-arena.accept.json`, `litmus-packages/drop-contracts/allocator-without-what-it-needs.reject.json`, `litmus-packages/drop-contracts/arena-asked-after-the-drop.accept.json`, `litmus-packages/drop-contracts/arena-gone.reject.json`, `litmus-packages/drop-contracts/arena-not-asked.reject.json`, `litmus-packages/drop-contracts/arena-vector-as-discard.reject.json`, `litmus-packages/drop-contracts/arena-vectors-in-a-vector.accept.json`, `litmus-packages/drop-contracts/box-of-file-hidden.reject.json`, `litmus-packages/drop-contracts/box-of-file.accept.json`, `litmus-packages/drop-contracts/derive-over-an-arena.accept.json`, `litmus-packages/drop-contracts/derive-recursive.accept.json`, `litmus-packages/drop-contracts/generic-allocator-needs-left-out.reject.json`, `litmus-packages/drop-contracts/generic-allocator.accept.json`, `litmus-packages/drop-contracts/malloc-vector-as-discard.reject.json`, `litmus-packages/drop-contracts/recursive-written-drop.accept.json`, `litmus-packages/drop-contracts/unmarked-parameter-needs-nothing.accept.json`, `litmus-packages/drop-contracts/vector-of-linear.reject.json`, `litmus-packages/drop-contracts/vector-over-any-allocator.accept.json`, `litmus-packages/drop-contracts/vector-without-its-arena.reject.json`, `litmus/allocator/box-drop-without-arena.reject.prvb`, `litmus/mem-containers/vec-dropped-at-the-end.accept.prvb` |

None of the examples has been run. The parser reads all of them.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Drop` gets three associated types. `Iterator` and the closure traits of std get `NeedsMut`, so each implementation gets a line and each generic function over them an entry. `Allocator` gets both types. `Discard` is defined anew. `Drop` can be derived. The compiler supplies it for a `Discard` type without one, which is a second exception to `gen.impl.no-blanket`. A rule about types that implement `Drop` now speaks of a `drop` that the program writes. A trait value hides a type, which is `Discard` unless its bound says otherwise, as today |
| `using` blocks | The `exit` takes its permission after the block's locals are dropped, not before (`ops.using.deed`) |
| Contracts, logic and proofs | A drop's needs are found as those of any call. What an implicit drop gives is unnamed. `std::mem::drop(x)` names it, so every fact can still be named |
| Ownership and permissions | `perm.tuple.parts` replaces `perm.tuple.mut`. `Merged` is only ever borrowed, and unsized ([RFC 0052](0052-static-data.md)). An enum may have a `drop` of its own once [Core refuses to take such a value apart](../../issues/core-case-on-enum-with-drop.md) |
| Erasure and runtime behavior | A container's allocator is passed to its `drop` as an ordinary pointer. Zero-sized permissions pass nothing |
| Modules, compilation and caching | The three types are part of an implementation's signature. So whether a type is `Discard` is known without looking at a body |
| C interoperability | An `extern fn` that Proverb defines has the needs that it lists, as any function. A value whose needs it doesn't list can't be dropped in it |
| Fibers | A `drop` may wait if it lists `&mut Suspend` |
| Diagnostics | One new error: a value is dropped where a need of its `drop` isn't met. It names the value, the point and the need, and where the permission went if it was moved. The existing error for a permission that is needed twice names the closure and its entry if one of the two is a closure's, and for `for_each` suggests a loop |
| Trust model and Lean model | No new trust. The model gets the type `Merged` with its two places, the wider `drop`, and the new definition of `Discard` |

Expectation changes that the build makes with the owner's label:

- the examples that are refused because a `Vec` or a `Box` is lost, where it would now be dropped;
- `litmus-packages/fn-contract-entries/borrow-separate-places.reject.json`, which asks for a `&mut` tuple from separate permissions;
- the examples that spell the contract of `Drop`, `Iterator`, `Allocator` or a closure trait;
- the examples that are generic over an allocator and use it, such as `litmus/allocator/arena-fixed-size.accept.prvb`. They list what it needs.

## Alternatives

- **`drop` without a contract, as today.** Sound, but each early exit ends every container and every file by hand.
- **Containers that hold their allocator**, as in C++ and Rust. A vector in an arena is then a word larger, and the arena is shared by all of them. With `needs` it is found by its type.
- **A tuple in place of `Merged`.** Then a `Vec` of `Vec`s in one arena can't be dropped, nor a `map` be used whose two parts wait.
- **A rule for `drop` only**, which finds needs without counting them. It is smaller, but does nothing for iterators and closures.
- **Allocators borrowed with `&`.** One `&` can serve many parts. An arena's state changes at each request, so it would need a lock or a run-time check. And `Suspend` has to be `&mut`, or a lock block couldn't hold it.
- **`Allocator` without needs of its own.** No entry more for generic code. Then an allocator has to own or make whatever it uses, so two of them can't share an arena, and one behind a lock can't list `&mut Suspend`.
- **`Merged` as a shorthand for the tuple without doubles.** See above: which parts are doubles can't always be decided, and the number of pointers would depend on it.
- **Needs lists**, a new kind of trait member that names several borrowed permissions with their modes. It was the first version of this RFC. It would also close the gap that stays with `Merged`. The owner judged it too much for the language.
- **One `Needs`, borrowed with `&`.** A `drop` could then neither free memory nor wait.
- **An exception for `Malloc`**, or for every permission that anyone may make: `Vec<u8, Malloc>` would then be `Discard`, and the short `first` would take it. The owner refused it. One rule for all allocators is simpler.
- **One type for tuples with the same parts.** `((), ())` would be `()`, and an adapter over two things without needs would meet a bound `Needs = ()`. But a generic contract about `p.1` would speak of another component once the first one is a tuple. Nothing here needs it.
- **A tuple or a closure with such a part is linear.** This was the rule in the first versions. `Vec` could then be dropped and `(Vec, u32)` couldn't.
- **A `Drop` that follows from the fields.** Less to write, but a private field would change what a type asks of its users.
- **Defaults for associated types**, so that `type NeedsMut = ();` need not be written. A proposal of its own.

## Prior art

- **Rust:** `drop(&mut self)` takes nothing else. `Vec<T, A>` stores `A`. Work on `async` drop has gone on for years and is unstable. Rust's rule that a `Drop` implementation has the bounds of its type is the one that `values.drop.param` loosens by one bound.
- **C++:** the polymorphic allocators of C++17 store a pointer in each container. A destructor can't wait either.
- **Zig:** its unmanaged containers take the allocator in each call, `list.deinit(gpa)`, as Proverb's do today. Nothing checks that `deinit` is called, or gets the right allocator.
- **Austral** has linear types and no implicit drop. Everything is ended by hand.

I know of no language in which an implicit drop is checked against what the caller holds.

## Unresolved questions

The owner has answered the choices. The [issue](../../issues/drop-needs-and-gives.md) lists them, and what the text settles without having asked.

The compiler goes on making a missing `&mut Malloc` at a call (`fn.contract.ambient`, RFC 0090), and so at a drop too, because a drop is a call. [An issue](../../issues/ambient-permissions.md) keeps the question whether it should. The rules and examples here hold either way.

Left for later:

- defaults for associated types (N4);
- a lint for a `Discard` permission that an implicit drop gives and nobody uses.

Build order, each step in the Lean model first: `perm.tuple.parts`; `NeedsMut` on `Iterator` and the closure traits, and both types on `Allocator`; `Merged`; the contract of `Drop` with the check at each drop; the new `Discard` and the derive; `Vec` and `Box`.

Reviews: two of the first versions, on 2026-12-10, and two of this text, on 2026-12-26. The issue lists the findings and the answers. The answers to the last review were checked by its author only for form, not by another reader.
