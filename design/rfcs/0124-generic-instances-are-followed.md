# RFC 0124: Generic instances are followed

- **Status:** draft
- **Issue:** issues/following-generic-instances.md
- **Supersedes:** none

## Summary

A generic function may call another at a larger type, as long as the calls end.
Today a rule on the form of the calls rejects many programs whose calls do end,
among them iterator adapters written as Rust writes them. Instead, the compiler
follows the calls: from each function to the instances it needs, and from those to
the instances they need. A type argument nested more than 128 deep means that the
calls don't end, and is an error.

This amends `gen.recursion`. Every existing example keeps its outcome. One kind of
program that today's rule misses becomes an error: a type whose `drop` needs ever
larger types, for which a release build never ends today.

The RFC reverses one sentence of the rule, which the owner accepted on 2026-12-02 as
G4 of [core-generics-choices](../../issues/core-generics-choices.md): that no limit
on depth is a rule of the language. [RFC 0099](0099-projected-bounds.md) reverses
the same principle for the search for implementations.

Accepting this RFC authorizes the build. Nothing of it is on `main`. A trial of the
compiler gives the outcomes stated here, except for computed const arguments, which
the compiler doesn't support yet.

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

`K` gets larger with each call and the type it is called on gets smaller: from
`Map<Map<Upto>>` to `Map<Upto>` to `Upto`, where it ends. The owner chose this
design for the standard library's iterators on 2026-12-24. The alternatives are up to
23 times slower for `chain` and `flat_map`.

Today's rule looks at type parameters. It draws an arrow from a parameter to each
parameter that it can become part of, for every implementation a call might reach,
and rejects a circle that makes a type larger. `K` of `Map`'s `fold` becomes part of
`K` of any `fold`, including its own, so the circle is there whatever types the
program uses. Another program it rejects:

```proverb-loose
fn table<W: Copy + Sink>(w: W, rows: u32) -> u32 {
    each(rows, 0, [w] |t, row| each(row, t, [w] |t, x| t.wrapping_add(w.put(x))))
}
```

`each` is used at two closure types, and each holds `W` once. The rule can't tell
that the inner closure never becomes the outer one.

## Design

A function *needs* an instance of each generic function it calls, and an instance
needs others in the same way. The compiler starts at each function of the program,
follows what it needs, and remembers each instance, so that none is followed twice.

```proverb-loose
fn main() -> u32 {
    let mut sixfold = Map { source: Map { source: Upto { at: 0, end: 4 }, by: 2 }, by: 3 };
    sixfold.fold(0, Add {})
}
// main needs   Map<Map<Upto>>::fold<Add>
//   which needs  Map<Upto>::fold<MapStep<Add>>
//   which needs  Upto::fold<MapStep<MapStep<Add>>>, which needs no other
```

- **What needs an instance.** A call, taking a function's address, and the end of a
  value: ending a value of type `T` calls the `drop` of `T` and of the types it holds.
  Making a trait value needs the methods that its type names.
- **Generic functions are followed too**, each from its own type parameters, whether
  the program uses it or not. The method that a call on a type parameter reaches is
  not known there, so that call is followed only in an instance that fixes the
  parameter. A function that can never be used is therefore still an error where it
  is declared:

```proverb-loose
fn deep<T>(again: bool, x: T) -> u32 {
    if again { deep(again, Wrap { v: x }) } else { 0 }  // error[P0237]
}
```

- **Some errors come where a function is used.** `Pass::step` calls the method of
  another type at a larger type. It is fine where that is `Stop`, whose method calls
  nothing, and an error where it is `Pass` again:

```proverb-loose
impl Step for Pass {
    fn step<U, S: Step>(&self, x: U, next: &S) -> u32 { next.step(Wrap { v: x }, &next) }
}
first.step(1u32, &Stop {})   // accept
first.step(1u32, &first)     // reject: step<Wrap<u32>, Pass>, step<Wrap<Wrap<u32>>, Pass>, ..
```

  Today's rule rejects `Pass` in both programs.
- **The limits.** An instance may take a type argument that is at most 128 deep and
  has at most 65,536 parts. A type without type arguments is 1 deep and 1 part.
  `Wrap<T>` is one deeper than `T` and has one part more. An operator in a const
  argument counts like a type around its operands, so `N + 1` is one deeper than `N`
  and has two parts more. Logical arguments, such as the lifetime of a `Ref`, don't
  count. An endless family always passes a limit, because a program has finitely many
  types, constants and operators, and so finitely many arguments within both limits.
- **The size limit** stops a type that doubles at each step. `(T, T)` is only 18 deep
  when it has 131,071 parts, and writing out a deeper one would use up the memory.
- **The limits are part of the language**, so a package is accepted everywhere or
  nowhere, in both profiles and by `check`. A chain of 50 adapters nests its types 58
  deep, with 197 parts.
- **Declared types are unchanged.** `struct Grow<T> { next: Option<Ptr<Grow<(T, T)>>> }`
  is still rejected by its form, whether it is used or not.

### The error

P0237 is reported at a call that makes the type argument larger, as today. The
message says where the compiler started and shows the first instances that repeat:

```text
error[P0237]: `main` needs `fold` at ever larger types
   | self.source.fold(t, MapStep { k: k, by: self.by })
   | ^^^^ needs `Upto::fold` for `MapStep<Add>`, then for `MapStep<MapStep<Add>>`, ..
```

If that call is in another package, the error is at the last call before it in this
one.

## Rules

| Rule | Examples |
|---|---|
| `gen.recursion` | `litmus/gen-recursion/receiver-shrinks.accept.prvb`, `litmus/gen-recursion/receiver-comes-back.reject.prvb`, `litmus/gen-recursion/leaf-with-own-chain.accept.prvb`, `litmus/gen-recursion/nested-closures.accept.prvb`, `litmus/gen-recursion/ends-as-used.accept.prvb`, `litmus/gen-recursion/endless-as-used.reject.prvb`, `litmus/gen-recursion/drop-grows.reject.prvb`, `litmus/gen-recursion/const-argument-grows.reject.prvb`, `litmus/gen-recursion/depth-limit.accept.prvb`, `litmus/gen-recursion/depth-limit.reject.prvb` |

The six examples of RFC 0007 keep their outcomes and their errors keep their places.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None on what a signature says. Whether a use is accepted can depend on the body of the function used, also in another package. Today's rule reads those bodies as well. |
| Contracts, logic and proofs | None. Proofs and logical functions are erased and need no instance. Their own termination stays with `logic.fn.total` and `core.check.generic-logic`. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. A release build compiles the instances that this check followed from the program's own functions. A development build shares one body among instances and rejects the same programs. |
| Modules, compilation and caching | The limits are fixed numbers, so caches and separate compilation can't change an outcome. What std's own functions need is followed once, when std is built. |
| C interoperability | None. |
| Diagnostics | P0237 keeps its code and gets the message above. |
| Trust model and Lean model | Nothing trusts this check: it only makes sure that compiling ends. The Lean model's check of `gen.recursion` changes with the compiler's, and the two are compared on the examples. |

### Cost

Measured on the trial, in a new process each time, best of five:

| Program | Today's rule | Following |
|---|---|---|
| Each small example above | 8.5 to 9.4 ms | 2.5 to 3.7 ms |
| 400 chains of five adapters, 2,118 instances | 7.5 ms | 9.5 ms |

The trial also ran on every program in `litmus/`, `examples/`, `perf/` and the
standard library. 1,336 reach this check and are accepted, and the only ones it
rejects are examples of this rule that expect it.

About 2 ms of the second column is std's own functions, which the build will follow
only once. The rest is about 3 µs per instance, and a release build needs those
instances anyway. After an edit only the instances of the changed function are
followed again. An endless program is rejected within 8 ms, or 200 ms where the type
doubles at each step.

## Alternatives

- **Keep the rule on form, and allow growth where the receiver shrinks.** This
  accepts `Map` above. It rejects an iterator whose own `fold` builds another chain
  (`leaf-with-own-chain`), a named type around a fixed chain of adapters, and calls
  through an associated type, because form alone doesn't say that the receiver got
  smaller there.
- **Require that all type arguments together don't grow.** `Map` passes `MapStep`,
  which holds one part more than `Map` lost, as soon as a closure captures something.
  Which programs are accepted would then depend on such details.
- **Pass the inner `fold` a trait value**, which hides the closure's type. A trial in
  Rust is as fast. In Proverb a trait value may not hide a type that mentions a type
  parameter (`gen.any.closed`), so this needs a larger change to the language.
- **A step that may give nothing**, `Iterator::pull`, needs no change to the
  language. It is 7 to 23 times slower for `chain` and `flat_map`, and the owner
  decided against it.
- **Limits that a package can raise**, as in Rust. A package would then compile only
  where its user copies the setting.
- **Limit the number of instances too.** A finite program can need very many, such as
  two calls at different types at each of 100 levels. Its check then takes too long
  to wait for, as its build does in Rust. A limit would turn that into an error, and
  would also reject a very large ordinary program for its size.
- **Check only the functions that a program uses**, as Rust does. An endless generic
  function in a library would then be found by its first user and not by its author.

## Prior art

- **Rust** follows instances while it generates code, and stops at `recursion_limit`,
  128 unless a crate raises it. Its `type_length_limit` is
  [enforced only with an unstable flag](https://doc.rust-lang.org/reference/attributes/limits.html).
  `cargo check` accepts an endless program, because it generates no code. Here `check`
  and both profiles agree.
- **Go** has the rule that Proverb has today. It
  [rejects a cycle that contains a derived type](https://go.dev/src/go/types/mono.go)
  as an "instantiation cycle".
- **C++** leaves the limit to the compiler, and recommends at least 1,024 nested
  instantiations. Programs therefore differ between compilers.

## Unresolved questions

None beyond the owner's choices in
[the issue](../../issues/following-generic-instances.md), which recommends this text.
