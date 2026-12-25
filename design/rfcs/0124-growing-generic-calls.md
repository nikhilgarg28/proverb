# RFC 0124: Generic calls that grow a type

- **Status:** accepted
- **Issue:** issues/growing-generic-calls.md
- **Supersedes:** none

## Summary

A generic function may lead back to itself with a larger type, as long as the program
needs no generic function at a type that nests more than 128 deep. Today every program
in which a type might grow this way is rejected, among them iterator adapters written
as Rust writes them. The owner [accepted this](../decisions/rfc-0124-accepted.md) on
2026-12-24.

This replaces the text of `gen.recursion`. Every existing example keeps its outcome.
Three kinds of program that are accepted today become errors. Two are described by the
rule: a program that needs a generic function at a type nested more than 128 deep
without any recursion, and one where the `drop` of a type needs ever larger types. The
third needs more than a million types for one function, where the compiler may give up.

The RFC reverses one sentence of the rule, which the owner accepted on 2026-12-02 as
G4 of [core-generics-choices](../../issues/core-generics-choices.md): that no limit
on depth is part of the language. The owner agreed to a limit of the same kind for the
search for implementations on 2026-12-23
([decision](../decisions/projected-bounds-in-implementations.md)).

Accepting this RFC authorizes the build. Nothing of it is on `main`. A trial in the
compiler gives the outcome of every example below, and the accepted ones run in
development and release builds. The trial covers neither trait values nor calls through a
bound on a derived trait, because the compiler can't build those programs yet.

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

### The rule

A release build compiles a generic function once for each type it is used with. Each
such copy is an *instance*, and it needs further instances for the calls in its body:

```proverb-loose
let mut sixfold = Map { source: Map { source: Upto { at: 0, end: 4 }, by: 2 }, by: 3 };
sixfold.fold(0, Add {})
// needs  Map<Map<Upto>>::fold<Add>
// needs  Map<Upto>::fold<MapStep<Add>>
// needs  Upto::fold<MapStep<MapStep<Add>>>, which calls no other `fold`
```

`u32` nests 1 deep, and so does any type without type parameters, whatever its fields.
`Wrap<u32>` nests 2 deep and `(Wrap<u32>, bool)` 3 deep. **A program is
rejected if it needs an instance with a type that nests more than 128 deep.** In the
example the deepest type nests 3 deep.

This finds every program whose instances don't end. A program names finitely many
types and numbers, so only finitely many types nest at most 128 deep. Endless
instances therefore need a deeper one at some point.

That argument needs one thing: a program can't compute a const argument from a const
parameter, as in `up<{ N + 1 }>`, because such numbers can grow without end while no
type gets deeper. The rule now says so. `types.param.const` still allows it, but the
owner has since [decided against it](../decisions/rfc-0058-const-generics.md), and the
compiler already rejects it.

An instance needs all that its body can use, whether or not that code can run:
functions it calls or takes the address of, operators, `for`, `?`, the `drop` of
values that end and of all that they can hold, and the methods behind a trait value
that it makes. Proofs and logical arguments are erased and take no part.

### Functions on their own

A function that can never work should be an error where it is declared, not where
somebody first calls it. So every function is also checked by itself, used or not. Its
type parameters then stand for unknown types, which nest 1 deep:

```proverb-loose
fn deep<T>(again: bool, x: T) -> u32 {
    if again { deep(again, Wrap { v: x }) } else { 0 }  // error[P0237]
}
```

Some calls can't be judged there. `s.next()` below belongs to a type that only the
caller knows, so what it needs counts where `S` is known. `S::Next` is an unknown type
as well and nests 1 deep, unless a bound says which type it is. So is `S::Next::Next`,
and both count as the same type. Checked by itself, `run` therefore needs `run` for `S`
and for one more type. The whole program needs it for `Ping` and for `Pong` too, and is
accepted:

```proverb-loose
fn run<S: State>(more: u32, s: S) -> u32 {
    if more == 0 { s.id() } else { run(more.wrapping_sub(1), s.next()) }
}
// Ping::Next is Pong, and Pong::Next is Ping
```

A call counts at once if its implementation is known even though a type isn't: one
that covers every type, such as `derive impl<T> Relay for T`, is used for an unknown
type too.

A default method is checked for each implementation that inherits it. An
implementation that may not meet a bound on the method itself, such as
`where Self: Small`, is left out. Its uses are checked where the types are known.

Behind a trait value, a method with type parameters of its own has one body for all
callers. Its parameters are unknown types there. The caller hands it the member tables
of the types it is called with, so the functions in those tables count at the call.

### Closures

A closure's type has as its arguments all type parameters of the function and the
implementation around it, `Self` in a default method among them, whether it uses them
or not. It is so in Rust as well. (`gen.any.closed` is about something else, and counts
only what a closure mentions.) This matters where two functions pass each other
closures:

```proverb-loose
fn f(n: u32, k: |u32| -> u32) -> u32 {
    if n == 0 { k(1) } else { g(n.wrapping_sub(1), |x| x) }  // error[P0237]
}
fn g(n: u32, k: |u32| -> u32) -> u32 { f(n, k) }
```

`k` has a type parameter of its own, so `|x| x` is a different type each time `f` runs
for a different `k`.

### The limit

An iterator chain needs one level of nesting for each adapter, so 128 leaves room. The
limit is part of the language: `check`, development builds and release builds reject
the same programs, and a package that is accepted by itself isn't rejected because of
code that never uses it.

The limit is on how deep a type nests, not on how large it is. A type that doubles 17
times, `(T, T)` in place of `T`, has over 130,000 parts and is accepted.

A program can also need a huge number of instances that all stay under the limit. It
can count in binary with its types, for example, and needs about 2^128 of them before
one nests too deep. Such a program only exists to break a compiler. So that the check
always ends in practice, the compiler may give up when one function is needed with
more than a million different types. This is a limit of the compiler, as running out
of memory is. `small-types-without-end` below is rejected this way in practice. So is a
function of ten type parameters that calls itself with all their orders, which needs 3.6
million instances. Release builds of it run out of memory today.

### Declared types

A declared type may not lead back to itself at ever larger types either, as
`struct Grow<T> { next: Ptr<Grow<(T, T)>> }` does. That part of the rule keeps its
check, which looks at the declarations alone, has no limit, and rejects a few types that
would end. Only the wording is new, because today's rule names it in half a sentence.

### The error

P0237 stays the code, reported at the call that needs the type that nests too deep:

```text
error[P0237]: this needs `deep` at a type that nests more than 128 deep
   | deep(again, Wrap { v: x })
   | ^^^^ needs `deep` for `Wrap<T>`, then for `Wrap<Wrap<T>>`, ..
```

The types are shown where the last steps repeat a pattern, as here. If the call is in
another package, the error is at the last call before it in this one.

## Rules

| Rule | Examples |
|---|---|
| `gen.recursion` | `litmus/gen-recursion/address-grows.reject.prvb`, `litmus/gen-recursion/closure-in-generic-function.reject.prvb`, `litmus/gen-recursion/declared-type-grows.reject.prvb`, `litmus/gen-recursion/depth-limit.accept.prvb`, `litmus/gen-recursion/depth-limit.reject.prvb`, `litmus/gen-recursion/drop-grows-and-ends.accept.prvb`, `litmus/gen-recursion/drop-grows.reject.prvb`, `litmus/gen-recursion/endless-as-used.reject.prvb`, `litmus/gen-recursion/ends-as-used.accept.prvb`, `litmus/gen-recursion/grows-two-ways.reject.prvb`, `litmus/gen-recursion/grows-whatever-the-caller.reject.prvb`, `litmus/gen-recursion/grows-without-recursion.accept.prvb`, `litmus/gen-recursion/implementation-for-all-types-grows.reject.prvb`, `litmus/gen-recursion/inherited-default-grows.reject.prvb`, `litmus/gen-recursion/leaf-with-own-chain.accept.prvb`, `litmus/gen-recursion/many-small-types.accept.prvb`, `litmus/gen-recursion/nested-closures.accept.prvb`, `litmus/gen-recursion/next-type-by-trait.accept.prvb`, `litmus/gen-recursion/part-comes-back.reject.prvb`, `litmus/gen-recursion/receiver-comes-back.reject.prvb`, `litmus/gen-recursion/receiver-shrinks.accept.prvb`, `litmus/gen-recursion/small-types-without-end.reject.prvb`, `litmus/gen-recursion/type-by-trait-argument-grows.reject.prvb`, `litmus/gen-recursion/type-that-doubles.accept.prvb` |

The six examples of RFC 0007 keep their outcomes, and their errors keep their places.

Two parts of the rule have no example, because the compiler can't build such programs
yet: a default method with a bound on `Self`, and a method with type parameters of its
own behind a trait value. Operators, `for` and `?` have none either. They have become
method calls when the check runs.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None on what a signature says. |
| Contracts, logic and proofs | None. `logic.fn.total` and `core.check.generic-logic` govern the recursion of proofs. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. A development build shares one body among instances and rejects the same programs. |
| Modules, compilation and caching | Release builds keep compiling one copy per instance (`gen.compile`). The check reads the bodies of called functions, in other packages too, as today's rule does. Editing a body can therefore change whether a use elsewhere is accepted, although a call is otherwise checked against the signature alone (`mod.check`). The rule now says so. |
| C interoperability | None. An `extern` function has no body and needs nothing. |
| Diagnostics | P0237 keeps its code. Its page gets the new messages. |
| Termination of implementations and finite types | None. RFCs 0044 and 0045 judge declarations by form and need no limit on depth. They stay as they are. |
| Trust model and Lean model | Nothing trusts this check. It only makes sure that compiling ends. The Lean model's check changes with the compiler's, and the two are compared on the examples. |

### Cost

The check follows the instances that a release build would compile, without compiling
them. Equal types are stored once, so a type that doubles with each step costs no more
than another. `check` and development builds, which don't make these instances, do the
same work.

The trial ran on every program in `litmus/`, `examples/`, `perf/` and the standard
library. 1,336 programs are accepted by today's check. All of them stay accepted, and
the deepest type that any of them needs nests 4 deep.

| Best time in the trial | Time |
|---|---|
| Today's check, small program | 9.4 ms |
| New check, small program: reading all functions | 4.3 ms |
| New check, small program: following its instances and those of the standard library (7,100) | 1.6 ms |
| Following 400 chains of 5 adapters (3,600 more instances) | 0.8 ms |
| Rejecting an endless program | under 1 ms after reading |
| Giving up after a million instances | 0.7 to 4 s |

So following costs about 0.25 µs for each instance that a release build compiles.
Reading and following the standard library's own functions, nearly all of the time
above, can be stored with the library.

### What stays as it is

Later stages of the compiler write out a type in full. A type that doubles 17 times
takes 3 s to build, and 22 times doesn't finish, with or without recursion. This RFC
doesn't change that.

## Alternatives

- **Keep today's rule.** Iterator chains then need another design, such as a step that
  may give nothing. It stayed 7 to 23 times slower than Rust for `chain` and
  `flat_map` in the measurements behind the owner's
  [choice](../decisions/adapters-fold-as-in-rust.md).
- **Allow growth where the receiver shrinks**, judged by form. This accepts `Map`
  above. It rejects an iterator whose own `fold` builds another chain
  (`leaf-with-own-chain`), because its form doesn't say that the receiver got smaller.
- **Count the calls that grow a type** instead of measuring types. The second draft
  did. It needs definitions of when a call grows a type and when it can come back.
  Whether a program was accepted could then depend on code that it never uses.
- **Estimate first** how deep each parameter's type can get, and follow only functions
  that may pass the limit. The trial had this. It took as long as following all
  instances of a small program, and the last review found programs where it was wrong.
  The compiler may still do it for large programs, if the outcome stays the same.
- **Limit how many instances a program may need**, as part of the language. A very
  large ordinary program could pass the limit, or the limit is too high to stop an
  endless one quickly.
- **Pass the inner `fold` a trait value**, which hides the closure's type. In a trial
  in Rust it is as fast. In Proverb a trait value may not hide a type that mentions a
  type parameter (`gen.any.closed`), so this needs a larger change to the language.
- **Let a package raise the limit**, as in Rust. The package would then compile only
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

None. The owner's choices are in [the issue](../../issues/growing-generic-calls.md).

The build has three steps: the check in the Lean model with its comparison against the
examples; the check in the compiler, which replaces today's and the limit of 64 that
release builds have of their own; and storing the library's part. It is done when all
examples have their outcome in both models, the programs above stay accepted, and the
check is no slower than today's. Trait values get their examples when the compiler can
build them from source.
