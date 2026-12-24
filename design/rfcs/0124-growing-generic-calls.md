# RFC 0124: Generic calls that grow a type

- **Status:** draft
- **Issue:** issues/growing-generic-calls.md
- **Supersedes:** none

## Summary

A generic function may lead back to itself with a larger type, as long as the calls
end. Today every such program is rejected, among them iterator adapters written as
Rust writes them.

Today's rule stays as a first test, and what it accepts is accepted as before.
Where it finds a recursive call that makes a type larger, the compiler no longer
rejects the program at once. It follows these calls with the types that the program
uses, and rejects the program if more than 128 of them build on each other.

This amends `gen.recursion`. Every existing example keeps its outcome. A program that
is accepted today can become an error in one case: the `drop` of a type needs ever
larger types. Today a release build of such a program doesn't finish.

The RFC reverses one sentence of the rule, which the owner accepted on 2026-12-02 as
G4 of [core-generics-choices](../../issues/core-generics-choices.md): that no limit
on depth is part of the language. The owner agreed to the same change for the search
for implementations on 2026-12-23
([decision](../decisions/projected-bounds-in-implementations.md)).

Accepting this RFC authorizes the build. Nothing of it is on `main`. A trial in the
compiler gives the outcome of every example below. It doesn't cover trait values,
which the compiler can't build from source yet.

## Motivation

`fold` runs a closure on each item of an iterator. An adapter such as `map` is fast
when its `fold` passes the inner iterator's `fold` a closure that does both steps,
because there is then one loop:

```proverb-loose
impl<I: Source> Source for Map<I> {
    fn fold<K: Step>(&mut self, t: u32, k: K) -> u32 {
        self.source.fold(t, MapStep { k: k, by: self.by })
        // P0237: recursive calls can grow the type argument for `K`
    }
}
```

`K` gets larger with each call, and the type it is called on gets smaller: from
`Map<Map<Upto>>` to `Map<Upto>` to `Upto`, where the calls end. The owner
[chose this design](../decisions/adapters-fold-as-in-rust.md) for the standard
library's iterators.

Closures inside closures are rejected as well:

```proverb-loose
fn table<W: Copy + Sink>(w: W, rows: u32) -> u32 {
    each(rows, 0, [w] |t, row| each(row, t, [w] |t, x| t.wrapping_add(w.put(x))))
}
```

This needs `each` at two closure types, and neither closure ever contains the other.

## Design

### Which calls count

A call *grows* a type when it passes, for a type parameter, a type that is built from
a type parameter of the caller: `Wrap<T>`, `(T, T)`, a closure that uses `T`, or
`T::Next`. Passing `T` itself doesn't grow it.

A growing call *repeats* when the type it passes can come back to the parameter that
it was built from. `Map`'s `fold` passes `MapStep<K>` as the `K` of another `fold`,
which can be `Map`'s again, so this call repeats. To see where a type can go, the
compiler follows type parameters from function to function. It assumes that a method
called on a type parameter can be that of any implementation that fits, and that
ending a value of type `T` can run any `drop` in the program.

A program without a repeating growing call is accepted. This is today's rule, except
that today's rule doesn't look at `drop`. Large types alone are no problem: functions
that never lead back to each other may pass on larger types without any limit.

### Following them

In any other program, the compiler follows the calls that can lead to a repeating
one, with their types. A function together with the types it is used at is an
*instance*. For each instance the compiler counts the repeating growing calls on the
way to it:

```proverb-loose
let mut sixfold = Map { source: Map { source: Upto { at: 0, end: 4 }, by: 2 }, by: 3 };
sixfold.fold(0, Add {})
// 0  Map<Map<Upto>>::fold<Add>
// 1  Map<Upto>::fold<MapStep<Add>>
// 2  Upto::fold<MapStep<MapStep<Add>>>, which calls no other `fold`
```

An instance that takes more than 128 of them, by the shortest way, is an error. This
finds every program whose instances don't end: a program has finitely many functions,
so 128 calls that grow a type lead to finitely many instances.

- **Every function is followed**, whether the program uses it or not. It starts with
  its type parameters left open, so a function that can never work is an error where
  it is declared. A default method is followed for each implementation that inherits
  it.

```proverb-loose
fn deep<T>(again: bool, x: T) -> u32 {
    if again { deep(again, Wrap { v: x }) } else { 0 }  // error[P0237]
}
```

- **Some calls wait for the caller's types.** While `S` is open, nothing is known of
  a method called on `S`, or of a type such as `S::Next`. Such a call is followed only
  where `S` is known. This program needs just `run<Ping>` and `run<Pong>`, and is
  accepted:

```proverb-loose
fn run<S: State>(more: u32, s: S) -> u32 {
    if more == 0 { s.id() } else { run(more.wrapping_sub(1), s.next()) }
}
// Ping::Next is Pong, and Pong::Next is Ping
```

- **Calls that aren't written as calls count too**: operators, `for`, `?`, taking a
  function's address, and the `drop` of a value that ends. A function without a body,
  such as an `extern` one, needs nothing.
- **Trait values.** Making a trait value needs the methods and the `drop` of the type
  that it hides. A generic method called on a hidden type needs that method of every
  implementation of the trait, because the type isn't known at compile time.
- **Logical and const arguments take no part.** Proofs are erased. A const argument is
  a literal, a constant or a const parameter
  ([decision](../decisions/rfc-0058-const-generics.md)), so there are finitely many.

### The limits

- **128 repeating growing calls.** An iterator chain needs one for each adapter.
- **Size 65,536** for a type that such a call passes, measured as in
  [chapter 44](../../spec/44-proposed-impl-termination.md). A type that doubles with
  each call, like `(T, T)`, would fill the memory long before the 128th.

The limits are part of the language, so a package is accepted everywhere or nowhere:
by `check`, in development builds and in release builds.

The number of instances has no limit. Two repeating calls with different types at
each of 100 levels need more instances than any compiler can follow. Today such a
program is rejected at once. With this RFC its check doesn't finish, as in Rust.

### The error

P0237 stays the code, reported at the growing call. When the types never end, it
shows the first instances that repeat:

```text
error[P0237]: these calls need `deep` at ever larger types
   | deep(again, Wrap { v: x })
   | ^^^^ needs `deep` for `Wrap<T>`, then for `Wrap<Wrap<T>>`, ..
```

The compiler can't tell a long program from an endless one. When the types on the way
don't show a pattern, the error therefore states the limit that was passed and the
function where it started. If the call is in another package, the error is at the last
call before it in this one.

## Rules

| Rule | Examples |
|---|---|
| `gen.recursion` | `litmus/gen-recursion/drop-grows.reject.prvb`, `litmus/gen-recursion/endless-as-used.reject.prvb`, `litmus/gen-recursion/ends-as-used.accept.prvb`, `litmus/gen-recursion/growing-calls-limit.accept.prvb`, `litmus/gen-recursion/growing-calls-limit.reject.prvb`, `litmus/gen-recursion/grows-without-recursion.accept.prvb`, `litmus/gen-recursion/inherited-default-grows.reject.prvb`, `litmus/gen-recursion/leaf-with-own-chain.accept.prvb`, `litmus/gen-recursion/nested-closures.accept.prvb`, `litmus/gen-recursion/next-type-by-trait.accept.prvb`, `litmus/gen-recursion/receiver-comes-back.reject.prvb`, `litmus/gen-recursion/receiver-shrinks.accept.prvb`, `litmus/gen-recursion/small-types-without-end.reject.prvb`, `litmus/gen-recursion/type-size-limit.accept.prvb`, `litmus/gen-recursion/type-size-limit.reject.prvb` |

The six examples of RFC 0007 keep their outcomes, and their errors keep their places.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None on what a signature says. |
| Contracts, logic and proofs | None. `logic.fn.total` and `core.check.generic-logic` govern the recursion of proofs. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. A development build shares one body among instances and rejects the same programs. |
| Modules, compilation and caching | The check reads the bodies of called functions, in other packages too, as today's rule does. Editing a body can therefore change whether a use elsewhere is accepted, although a call is otherwise checked against the signature alone (`mod.check`). The rule now says so. |
| C interoperability | None. |
| Diagnostics | P0237 keeps its code. Its page gets the new messages. |
| Trust model and Lean model | Nothing trusts this check. It only makes sure that compiling ends. The Lean model's check changes with the compiler's, and the two are compared on the examples. |

### Cost

The trial ran on every program in `litmus/`, `examples/`, `perf/` and the standard
library. 1,336 of them reach this check, and none has a repeating growing call apart
from the examples that expect the error. They need the first test only.

| Measured in the trial | Time |
|---|---|
| Today's check, small program | 9.8 ms |
| First test, small program | 11.4 ms |
| Following, chains of 3 to 50 adapters | 2 to 7 ms more |
| Following, 400 chains of 5 adapters | 9.5 ms more |
| Finding endless calls | 5 to 14 ms more, 230 ms where the type doubles |

Nearly all of the first test, and about 2 ms of following, is spent on the standard
library's own functions. The build will store that part with the library. After an
edit, only instances of changed functions, and new instances that they need, are
followed.

## Alternatives

- **Allow growth where the receiver shrinks**, judged by form. This accepts `Map`
  above. It rejects an iterator whose own `fold` builds another chain
  (`leaf-with-own-chain`) and a named type around a fixed chain of adapters, because
  their form doesn't say that the receiver got smaller.
- **Follow the instances of every program**, without the first test. The first draft
  did. A program of 24 functions, each calling the next with two types, needs over 16
  million instances. A development build of it takes 0.4 seconds today and would no
  longer finish.
- **Limit the depth of types.** The first draft did. A program can count in binary
  with its types and go through 2^128 of them before one is 128 deep
  (`small-types-without-end`).
- **Limit the number of instances.** That would reject a very large program for its
  size, unless the limit is too high to help.
- **Pass the inner `fold` a trait value**, which hides the closure's type. In a trial
  in Rust it is as fast. In Proverb a trait value may not hide a type that mentions a
  type parameter (`gen.any.closed`), so this needs a larger change to the language.
- **Let a package raise the limits**, as in Rust. The package would then compile only
  where its user copies the setting.

## Prior art

- **Rust** follows instances when it generates code. It stops when more than 128
  instances of one function lie on one path, or the number that a crate sets with
  [`recursion_limit`](https://doc.rust-lang.org/reference/attributes/limits.html).
  `cargo check` generates no code and accepts an endless program.
- **Go** has the rule that Proverb has today. It
  [rejects](https://go.dev/src/go/types/mono.go) a cycle in which a type grows, as an
  "instantiation cycle".
- **C++** leaves the limit to the compiler, and recommends at least
  [1,024 nested instantiations](https://eel.is/c++draft/implimits).

## Unresolved questions

None beyond the owner's choices in
[the issue](../../issues/growing-generic-calls.md), which recommends this text.
