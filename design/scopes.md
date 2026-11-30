# Scopes: `using`

- **Status:** accepted

A study of a statement that enters something for a block and is guaranteed
to leave it. Its first use is to let a stored closure read a local through
the lifetime library. The rules are in chapter 6 (`ops.using`) and chapter
10 (`life.lend`) of the specification; U1 to U5 were accepted as
recommended.

## The need

An adapter such as `filter` stores its closure, so the closure owns what it
captures and cannot capture a borrowed place
([iteration](iteration.md), [owning closures](owning-closures.md)). A
`Ref<k, T>` from the lifetime library is a value and can be captured. What
is missing is a cheap way to get one.

- A library function `lend(&x)` cannot do it: when it returns, the borrow
  of `x` ends, and the `Ref` it returned is still usable.
- The library's closure scope, `x.shared(|k, r, alive| ..)`, can, but the
  code inside is a closure body, where `return` and `?` do not leave the
  enclosing function.

Something has to tie the reference's lifetime to a stretch of the caller's
code. Only the language can do that.

## The statement

```
using allowed = allowed.lend();            // to the end of the enclosing block

using allowed = allowed.lend() {           // to the end of this block
    ..
}
```

The second form means `{ using allowed = allowed.lend(); .. }`. A struct
literal directly before the `{` is parenthesized, as in the head of an `if`.

`using name = e;` does four things:

1. Evaluates `e`, a place whose type implements `Scope`.
2. Calls `enter` on it and binds `name` to the result. The permission that
   `enter` gives is in scope from here.
3. Holds the place for the rest of the block, as an alias does
   ([values.alias](../spec/03-values-and-places.md)).
4. Calls `exit` at the end of the block and before every `return`, `break`,
   `continue` and `?` that leaves it.

```
interface Scope {
    type Key: Logical;                 // what names one entry
    type Inside<k: Key>;               // what the name is bound to
    type Token<k: Key>;                // the permission held while inside

    fn enter(&self) -> (k: Key, x: Inside<k>) gives(Token<k>);
    fn exit<k: Key>(&self) needs(Token<k>);
}
```

`enter` and `exit` are called only by `using`. A program cannot call them
itself, as it cannot call `drop`.

The language knows this interface and nothing about what implements it.

## Lending, in the library

```
struct Lending<T> { what: T }                              // a view of the thing lent

interface Lend { fn lend(&self) -> &Lending<Self>; }       // with its one implementation, for every T

impl<T> Scope for Lending<T> {
    type Key = Lifetime;
    type Inside<k> = Ref<k, T>;
    type Token<k> = Alive(k);

    fn enter(&self) -> (k: Lifetime, r: Ref<k, T>) gives(Alive(k)) { .. }
    fn exit<k: Lifetime>(&self) needs(alive: Alive(k)) { end(alive); }
}
```

`lend_mut` and `LendingMut` give a `RefMut<k, T>` the same way. When that
scope exits, the value then in the place is the reference's final value.

`enter` rests on one new trusted rule of the lifetime library: a place
held by `&` may be lent for a lifetime that ends while it is still held.
`using` is what makes the condition true.

## The function this was for

```
fn pick(xs: &Vec<User>, allowed: &Set<Id>) -> u32 {
    using allowed = allowed.lend();
    let mut total = 0;
    for u in xs.iter().filter(move |u| allowed.contains(&u.id)) {
        total += u.score;
    }
    total
}
```

The closure owns a copy of the `Ref`. `return` and `?` behave as usual.

## Why it is sound

**The reference cannot be used after the block.** Reading through a
`Ref<k, T>` needs `Alive(k)`. The `exit` that `using` inserts consumes it.
Wherever a copy of the reference went, it is useless afterwards.

**The reference cannot leave the block anyway.** `k` is a name bound by the
`using` and local to its block. A value whose type mentions `k` cannot be
given a type outside it, so it cannot be returned or put in a collection
declared outside.

**The token cannot be taken elsewhere.** If the program moves `Alive(k)`
away, or ends it by hand, the inserted `exit` has no token and the block
fails to check. So enter and exit cannot be separated.

**The place cannot change underneath.** It is held for the block: readable
and not writable for `lend`, untouchable for `lend_mut`.

**Nothing is inferred.** The extent is a block, known from the syntax.

## Programs that must be rejected

```
using r = set.lend();
set.insert(id);                     // set is held for the block
```

```
let keep;
{
    using r = set.lend();
    keep = r;                       // r's type mentions a lifetime local to this block
}
```

```
using r = set.lend();
end(alive);                         // the token is gone; the exit at the end of the block cannot run
```

```
let r = Scope::enter(&set.lend());  // enter is not callable
```

```
fn leak(set: &Set<Id>) -> Ref<k, Set<Id>> {        // no k in scope to name
    using r = set.lend();
    r
}
```

## Programs that must be accepted

```
using r = set.lend();
if set.is_empty() { return 0; }     // set is still readable; exit runs before the return
```

```
for batch in batches.iter() {
    using seen = seen.lend();       // one scope per iteration
    ..
}
```

```
using (a, b) = (x.lend(), y.lend());        // two scopes, exited in reverse order
```

```
let n = using s = text.lend() { count(s) };  // the block form yields its block's value
```

## Other uses

The interface is not about lifetimes.

- A lock: `using data = mutex.lock();`
- A transaction: begun on entry, rolled back on exit unless committed.
- A span of a trace or a timer.

## What it does not do

`exit` is called by the compiler with a fixed signature, and a scope value
cannot hold a borrow. So `exit` cannot be given an argument such as an
allocator or a runtime. Releasing a container that takes its allocator per
call, or closing a file through a runtime, on every way out of a block is
therefore still unanswered; that needs code at block exit that can name
locals, which is `defer`. It is left with the open question on cleanup at
early exit.

## What it needs

| Piece | Kind | State |
|---|---|---|
| `using`, in both forms | Language | Proposed here |
| An associated type with a logical parameter: `type Inside<k: Key>` | Generics | Not in the specification |
| `Scope`'s methods callable only by `using` | Language | Proposed here |
| `Lend`, `Lending`, and one trusted rule | Lifetime library | Proposed here |
| A permission parameter on predicate and cursor interfaces, so `Alive(k)` reaches a stored closure's body | Library | The `Iterator` interface already has one |
| A method call that looks through `Deref`: `allowed.contains(..)` on a `Ref` | Language | Not in the specification |

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| U1 | `using name = e;` to the end of the enclosing block, and `using name = e { .. }` for its own block | Yes |
| U2 | The `Scope` interface, with `enter` and `exit` callable only by `using` | Yes |
| U3 | Associated types may take a logical parameter | Yes |
| U4 | `Lend` and `LendMut` in the lifetime library, with one new trusted rule | Yes |
| U5 | No `defer` or `errdefer` now | Yes; they belong to the cleanup question |

## Not done

- How the permission a stored closure's body uses becomes the permission
  parameter of the interface it implements.
- The order of exits against the drops of locals declared in between. The
  intent is reverse order of declaration throughout.
- Whether `exit` may fail, and what a `using` over something whose release
  can fail should do.
- The trusted rule is stated in words, not as a signature.
- In the core this should be a binding and explicit calls at each exit,
  with no new construct; that is not written.
