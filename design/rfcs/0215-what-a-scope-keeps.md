# RFC 0215: A value that a scope keeps from its start to its end

- **Status:** proposed
- **Issue:** issues/what-a-scope-keeps.md
- **Supersedes:** none

## Summary

The traits `During` and `DuringMut` get one more associated type, `Kept`. `enter` returns a value of it beside the
value for the body, and `exit` takes it back. The body never sees it. A shared scope may also promise something about the
value, which `exit` can rely on.

## Motivation

`using queue.lock() as mut q { .. }` takes a lock at its start and releases it at its end. Whoever takes the lock gets a
right to the word in memory that says "taken". Releasing the lock needs exactly this right, since otherwise any code could
release a lock that somebody else holds. The right is a linear value, so it can't be made again and can't be forgotten.

Today `enter` can give it to nobody:

- The body gets `Inside`. A body that got the right could give it away or release the lock early.
- `Body` (`ops.using.needs`) is lent to the body, and must be a permission that `exit` can name in its signature. The
  right names a place in memory that differs for each lock.
- The scope itself is only borrowed with `&`, so `enter` can't store the right there.

Other scopes want to keep something as well, such as the time at which they started.

## Design

```proverb
pub trait During {
    // .. as before ..
    type Kept: ?Discard + ?Send;
    logic fn kept(s: ModelOf<Self>, v: ModelOf<Self::Kept>) -> Prop;

    fn enter<k: Self::Key>(&self) -> (x: Self::Inside<k>, kept: Self::Kept)
        needs(&Self::Key::Held<k>, &Self::Needs, &mut Self::NeedsMut, &mut Self::Holds)
        gives(Self::Body, @(Self::entered<k>(self, x)), @(Self::kept(self, kept)));

    fn exit<k: Self::Key>(&self, kept: Self::Kept)
        needs(Self::Body, @(Self::Key::over(k)), @(Self::kept(self, kept)),
              &Self::Needs, &mut Self::NeedsMut, &mut Self::Holds);
}
```

A lock then reads like this, shortened:

```proverb
impl<T> During for Locking<T> {
    type Kept = Key<T>;      // the right to this lock's word
    logic fn kept(s: ModelOf<Self>, v: ModelOf<Key<T>>) -> Prop { v.at === s.word }

    fn enter<k: Lifetime>(&self) -> (x: RefMut<k, T>, kept: Key<T>) .. { /* take the lock */ }
    fn exit<k: Lifetime>(&self, kept: Key<T>) .. { /* give the key back */ }
}
```

- **The body can't reach the value.** It has no name in the source, and a call in the body doesn't find it when it looks
  for a permission by its type.
- **Every way out passes it on:** the end of the block, `return`, `break`, `continue` and `?`. A block in a loop enters
  anew each time, with a new value.
- **`kept` is a promise from `enter` to `exit`.** `enter` proves it, and `exit` may use it. It can't be wrong at `exit`,
  because the scope is borrowed with `&` for the whole block and nobody can change the value.
- **The body doesn't learn `kept`.** What the body should know belongs in `entered`.
- **`Kept` can't name the block's lifetime.** The lifetime is over when `exit` gets the value. A linear value that names a
  lifetime `k` is how code relies on `k` not ending yet: the handle of a scoped thread names `k`, and must be joined
  before `k` ends. If a scope could keep such a handle, the block would end `k` while the thread still uses it.
- **`DuringMut` has the type and no `kept`.** Its body may write the scope through `Inside`, so nothing that `enter` said
  about the scope has to hold at the end. A proof field in the value does for facts about the value itself.
- **A scope that keeps nothing** writes `type Kept = ();`, and `kept` with the body `true`.
- **Several scopes in one head** each keep their own value.

`Scope` and `ScopeMut` stay as they are. Their `Held` is a permission that the body can use, so it is no place for a hidden
value. No scope of these two traits needs one so far, and `Kept` can be added to them in the same way.

At run time the value is an ordinary local variable of the function. A permission or a proof in it takes no space.

### What was run

A trial build of the compiler, on top of the build of `ops.using.needs`. The examples below give the verdicts in the
table. Programs with the scopes of the accepted ones also ran on all three backends with the right results, among
them one whose head has two scopes. The other scopes in std keep `()`. Not tried: generic code that enters a scope known
only by its bound `S: During`, which that build can't compile with or without `Kept`.

## Rules

| Rule | Examples |
|---|---|
| `ops.using.kept` | `litmus-packages/using-kept/kept-on-every-way-out.accept.json`, `litmus-packages/using-kept/kept-by-an-exclusive-scope.accept.json`, `litmus-packages/using-kept/kept-by-two-scopes.accept.json`, `litmus-packages/using-kept/body-permission.accept.json`, `litmus-packages/using-kept/wrong-value-kept.reject.json`, `litmus-packages/using-kept/exit-that-asks-for-more.reject.json`, `litmus-packages/using-kept/kept-value-forgotten.reject.json`, `litmus-packages/using-kept/body-uses-what-is-kept.reject.json`, `litmus-packages/using-kept/body-relies-on-kept.reject.json`, `litmus-packages/using-kept/kept-names-the-lifetime.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two traits of std gain a type, and `During` a logic function. Every implementation of the two states them, and existing ones have to be changed. |
| Contracts, logic and proofs | One more fact for `exit` of a shared scope. |
| Ownership and permissions | The block owns the value between the two calls. It may be linear. Its type can't name the lifetime of the block. |
| Erasure and runtime behavior | A local variable, or nothing if the value has no size. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | The existing errors for a missing permission, a missing proof and a forgotten linear value. |
| Trust model and Lean model | No new trust. A `using` block is written out as calls of `enter` and `exit` before the core sees it, and the value is an ordinary variable there. The rules about the calls of `enter` and `exit` allow the extra result and argument. |

## Alternatives

**Two trusted functions in std** that hide the right in `enter` and bring it back in `exit`. The traits would stay as they
are, but nothing would check that the right comes back once and for the same lock, and the compiler would need an
exception for trusted functions of this kind outside foundation. The owner chose against it.

**`Kept<k>`, a type that may name the block's lifetime.** The first draft had it. The review found that it lets a handle of a
scoped thread outlive the lifetime that it names. Such a value could do nothing useful in `exit` anyway, since reading a
reference that lives for `k` needs a `k` that isn't over.

**`Kept` as a type that depends on the scope** (`Kept<s: ModelOf<Self>>`), in place of the function `kept`. The type would
then say which lock the value belongs to. The compiler doesn't treat two types as equal because their indices were proven
equal, so `exit` couldn't use the value without another step. It also fails for `DuringMut`, whose scope changes in between.

**A `kept` for `DuringMut` too.** It could only speak of the value and not of the scope, and a proof field in the value does
that already.

**A trait of its own for scopes that keep something**, or a default for the two members. With a trait of its own, scopes
that keep nothing would stay shorter, but there would be six scope traits in place of four. Std's traits have no defaults for
associated types today.

**Put the right into `Inside` and hide it from the body.** The body's value would have a part that nobody can see, and a
body that moves the whole value away would take the right along.

## Prior art

Rust, C++ and Python keep such a value in the guard object (`MutexGuard`, `std::lock_guard`, a context manager's `self`).
Linear Haskell and Koka pass it through a function that wraps the body (`withLock`), which is what `enter` and `exit` do
here with the value written out.

## Unresolved questions

One adversarial review found the hole with the lifetime, a sentence about tuples that contradicted another rule, and gaps in
the text. All are repaired. It found no way to use a kept value twice, to lose it, or to reach it from the body.

[The issue](../../issues/what-a-scope-keeps.md) records the owner's choice of `Kept`. It asks for the acceptance of this
text.
