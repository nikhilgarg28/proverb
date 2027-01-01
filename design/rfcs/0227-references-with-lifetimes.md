# RFC 0227: References as in Rust

- **Status:** accepted
- **Issue:** issues/references-with-lifetimes.md
- **Supersedes:** none

## Summary

`&'a T` and `&'a mut T` would be types with the meaning they have in Rust, and the only references.
They could be stored, returned and captured. A borrow would end after its last use, and no `using` block
would be needed for it. Proofs would know what a place holds after an exclusive borrow, however the reference travelled.

**The owner agreed on 2026-12-31 to one kind of reference, with no public `Ref` for now, and asked for this text.** On 2027-01-01 the owner agreed to the recommended option of
each of its six choices ([decision](../decisions/references-as-in-rust.md)). The owner accepted the RFC the same day ([decision](../decisions/rfc-0227-accepted.md)). The first two choices change the core, and the fourth adds trusted library rules. [The issue](../../issues/references-with-lifetimes.md) has the alternatives:

1. a rule in the core about holds at a join;
2. a rule in the core for function pointers with lifetimes;
3. a permission that generic functions and the methods of traits borrow without saying so;
4. new trusted rules of `std::lifetime` for the value that a borrow ends with;
5. a promise that the compiler adds to a function's interface: a `&mut` stored in a parameter is still the same one;
6. `(&mut a, &mut b)` is a tuple of two references, as in Rust, and no longer a `&mut (A, B)`.

The RFC would change many accepted rules. The [patch table](../../spec/227-proposed-references.md#applying-the-patch) lists them. The largest
changes are that a borrow becomes a value (`values.second-class`), that a bare name of a reference is the reference and not the value
there (`values.modes.bare`), and that any `&` lends, which reverses
[a decision of 2026-12-20](../decisions/explicit-lending.md) for borrows.

Nothing here is built. Some of it ran [by hand or in changed compilers](#what-has-been-run) that aren't meant to be merged.

## Motivation

A parser that keeps the text it reads is written today with a lifetime parameter, a
library type, a permission on each method and a block around its use:

```proverb-loose
struct Parser<k: Lifetime> { text: Ref<k, [u8]>, at: usize }

impl<k: Lifetime> Parser<k> {
    fn next(&mut self) -> Option<Ref<k, [u8]>> needs(&Alive<k>) { .. }
}

using bytes.lend() as r {
    let mut p = Parser { text: r, at: 0 };
    ..
}
```

With this RFC:

```proverb-loose
struct Parser<'a> { text: &'a [u8], at: usize }

impl<'a> Parser<'a> {
    fn next(&mut self) -> Option<&'a [u8]> { .. }
}

let mut p = Parser { text: &bytes, at: 0 };
```

- **Nesting.** Each `using` is a level of nesting, and has to be placed by hand where the
  borrow should end. "Look up a key, and insert it if it is missing" can't be written with
  one block, since the insertion has to come after the block and the lookup is inside.
- **Two systems.** `&T` and `Ref<k, T>` do the same job by different rules. A function that
  takes the first can't be given to code that stores the second.
- **Rust.** Agents know Rust's references well, and code that moves between the languages
  would keep its signatures ([RFC 0226](0226-mixed-crates.md)).

An earlier draft kept two kinds, and let the signature say which one a reference was. A reader could tell them apart: by how they were
written through, by what a proof knew, and by where a shorter lifetime had to be asked for. This text has one.

## Design

### One kind of reference

A reference is a value everywhere. The name `r` is the reference, and `*r` is what it refers to:

```proverb-loose
fn bump(n: &mut u32)
    gives(@(final!(n) === n + 1))
{ *n = *n + 1; }
```

The body is Rust's. The spelling is that of [RFC 0229](https://github.com/nikhilgarg28/proverb/pull/1201), a draft that the owner asked for, in place of the `n.*` of
[RFC 0148](0148-deref.md). The contract reads as today, because in a proof a reference stands for the value there.

Today `n = n + 1` would be written. So existing bodies change wherever they use the value behind a reference. Typing finds each such place, and the
error can suggest `*n`, so a tool can do most of it. How many places there are hasn't been counted.

### Lifetimes

`'a` names a value of the logical type `Lifetime`. Leaving it out works as in Rust, except
that a type is never written without its lifetimes: `Parser<'_>`, not `Parser`. A reader
can then see from a signature that something is borrowed. As in Rust, `fn larger(x: &u32, y: &u32) -> &u32` has to say
which parameter the result comes from. That is allowed without a lifetime today.

### The hidden permission

`Alive<'a>` stays in the core as an ordinary permission. A program doesn't see it. A function with `'a` in its signature borrows it,
and the compiler passes it on. If the part of the compiler that finds where borrows end is wrong, the core still refuses the program,
because the permission is gone. Building references into the core instead would add rules that have to be trusted.

Generic code is the hard case. `x.show()` for a `T: Show` may read through references that the caller of the generic function knows
about and its body doesn't:

```proverb-loose
struct View<'a> { n: &'a u32 }
impl<'a> Show for View<'a> { fn show(&self) -> u32 { *self.n } }

fn twice<T: Show>(x: &T) -> u32 { x.show() + x.show() }     // whose `Alive`?
```

By `refs.alive.trait`, each type has a hidden companion `Live`. For `View<'a>` it is `Alive<'a>`, for a type that
names no lifetime it is `()`, and for a `Pair<A, B>` it is made of those of `A` and `B`. A generic function borrows the `Live` of each of its type parameters, and a trait's method that of
`Self`. This is what `std`'s `Iterator` does by hand today with `Needs`, on nearly every method.

`Live` belongs to the type and not to each trait that it implements. An earlier version of this text had one for each trait. A review found that a function with a bound on a subtrait then couldn't call the
supertrait's methods, and that generic code couldn't let go a value whose `Drop` reads a borrow. With one for each type, neither needs a rule. A second companion, `Ends`, is what letting a value go needs, so that a plain reference may outlive what it borrowed as long as nobody uses it. The `Live` of an associated type, as `T::Item`, is reached by a
step that the compiler writes for each implementation.

The cost is that every generic function has one more permission in its contract for each type parameter. It is erased. For types without lifetimes it is `()`.
Written by hand, it adds about 76 µs of checking for each generic function in the slice of `std` described under "What has been run". That code is generic throughout, and takes about 60% longer to check. `std` has about 1,560 functions with type parameters by a rough count, and a check of all of it takes about
5 s on one thread. So we expect 2 to 3% more time for `std`. That is an estimate. About half of the time goes into the companions and their implementations, which the compiler can make only where something asks for them.

### Closures and function pointers

| Where the lifetime is | How it is chosen | Written |
|---|---|---|
| In a parameter: `\|x: &T\| ..`, `fn(&T) -> u32` | Anew by each call | Rarely, as `for<'a>` |
| In a capture: `[&x] \|y\| ..` | Part of the closure's type | Never, since the type has no name |
| In a trait value | Part of its type | `Any<\|S: Trait + 'a\| -> Box<S>>` |

A closure that borrows can be kept in a struct or returned, as long as its borrow lasts. Today it can only be passed to a call. The list of captures
is still written, so what a closure depends on stays visible. Calling a closure needs the `Alive` of what it captured. A closure implements a
trait, so that is the same `Live` as above.

**Function pointers.** `fn(&Pair) -> &u32` isn't a type today, and a pointer to a function that takes a `Ref` is refused. The core's rule for
the address of a function asks that no parameter is left open and that nothing is needed. The proposed rule
(`core.check.fn-address.lifetime`) lets a pointer type bind lifetimes, and a call lend `&Alive` for each. Nothing changes when the program runs, since a lifetime
and `Alive` take no space. It is a change to what is trusted. In the core, `&Alive` is a parameter as any other, so only the binding of lifetimes is new.
It is proved in Lean ([`PointerLifetimes`](https://github.com/nikhilgarg28/proverb/tree/spike/lean-pointer-lifetimes/lean/Proverb/CoreSpec/PointerLifetimes.lean), not for merging) that a call through such a pointer is accepted only if the direct call is, and
gives the same. The proof takes for granted what substitution does, and that the direct call's generic arguments are in order.

**C.** `extern fn` pointer types get the same (`refs.fn-pointer.extern`). A lifetime has no counterpart in C, so the C type of a callback such as `extern fn(&Row, &Row) -> bool` stays as it is, and `extern fn(&Row) -> &Name` becomes a type, which [RFC 0115](0115-foreign-boundary.md) had
to leave out. When C calls, nobody checks that what it passes is still borrowed. The trusted text of the import vouches for that, as it does today. One thing is new: a context may now hold a borrow. A library that uses it only during the call may get such a context. One that keeps it in a `Box`, as a timer does, may
not, or the callback would read through a borrow that has ended. In Rust the author of the binding has to remember to write `C: 'static` for this. Here the compiler asks for it.

### Where a borrow ends

The type of every value that holds a borrow names its lifetime. So a borrow is needed
exactly as long as a local with that lifetime in its type is still used (`refs.end`,
`refs.use`). The compiler finds this in one walk backward over a function. Unlike
Rust's borrow checker, it has no constraints between lifetimes to solve.

```proverb-loose
match map.get(&key) {
    Some(v) => use_it(v),       // the borrow of `map` ends after this
    None => map.insert(key, 1), // and here before it starts
}
```

Two kinds of use need care:

- **Proofs.** A proof that mentions a reference keeps the borrow going. Such a
  proof disappears before the program runs, so Rust has no such case. Without the rule, the compiler
  would have to say what a proof about an ended borrow means. A fact about the borrowed
  place itself stays known after the borrow.
- **`Drop`.** A value with a `Drop` keeps what it borrowed to the end of its scope, as in Rust.

### Borrows with one lifetime

```proverb-loose
let r = larger(&x, &y);     // fn larger<'a>(x: &'a u32, y: &'a u32) -> &'a u32
```

By `refs.share`, borrows whose lifetimes must be equal form a group. The compiler already works out that the
two are equal when it checks the types. The group's lifetime begins before the first of its
borrows, and all of them last until the last use of any.

### Shorter lifetimes

```proverb-loose
fn find(&mut self, k: &K) -> Option<&mut V> {
    let i = *self.index.get(k)?;       // a short borrow of `self.index`
    self.values.get_mut(i)              // a part of `self`, with the result's lifetime
}
```

Each borrow gets a lifetime of its own, also one that goes through a reference (`refs.shorter`). Only if typing makes it the lifetime of that reference, as
in the last line, is it a part of it (`refs.part`). This is decided after typing is done, so no order matters. Where a reference from the caller
meets a borrow of a local, or one from the caller with another lifetime, it is shortened. Nothing is written for either. An earlier draft had `&'_ p` for this.

A part may have the lifetime of any reference on the way to it, under Rust's condition: going back from the place, every reference up to the first shared one has to last long enough. So
a method can lend what a stored `&'a mut T` leads to for as long as `self` is borrowed, and can't lend it for `'a`. The caller vouches for "long enough" with one more hidden permission, `Outlasts<'a, 'b>`, and then keeps `'a` going as long as
`'b` is used.

Rust also shortens inside a type, and lets a `Vec<&'long T>` be passed as a `Vec<&'short T>`. This RFC doesn't.

### A borrow kept after a branch or a loop

```proverb-loose
let mut best = None;
for i in 0..xs.len() {
    if better(&xs[i], &best) { best = Some(&xs[i]); }
}
```

After the `if`, `xs` is borrowed on one path and not on the other. The core requires the
same holds on all paths that meet, and on each pass of a loop. So the borrow starts earlier: `xs` as a
whole is borrowed just before the loop (or, for an `if`, just after its condition), and `&xs[i]` is made from that reference where the program
says it (`refs.early`). Borrows of one place in two branches become one borrow before both. `project_ref` already makes a reference to a part with the
same lifetime, and is already trusted. The core needs no rule for this. The compiler would write the selector that `project_ref` needs, about 25 lines by hand for a struct of three
fields.

If the kept borrow goes through a reference that the loop itself made, as in `let u = &us[i]; best = Some(&u.name);`, it is a part of `u`, and the borrow of `us` is the one that starts early.

The place is protected from the earlier start. Rust accepts these, and they would be refused:

```proverb-loose
if c { kept = Some(&n); } else { n = 1; }       // `n` is written in the other branch
if c { n = 42; kept = Some(&n); }               // or in the same one, before the borrow
while .. { xs[i] = 1; kept = Some(&xs[i]); .. } // or in the loop, before the borrow
```

The error names the write, the borrow and the `if`. The remedy for the second is to write
`n` before the `if`. For the third it is to declare `kept` inside the loop, if no pass needs what an earlier one
kept. The first needs a copy or a different order.

### The rule for joins

Today, the holds after an `if` are those before it. When a borrow from before the `if` ends inside
its branches, that isn't so. The proposed rule (`core.check.join.release`): a hold that every
path to the join released isn't in force after it. One that only some paths released is an
error, as today.

This is a change to the checker that everything else relies on. In the trial it took about 50
lines there. The argument for it is short: after the join, the program has a hold less
on every path, and the place is what those paths left.

The rule has been tried in the Lean model of the core ([`spike/lean-join-release`](https://github.com/nikhilgarg28/proverb/tree/spike/lean-join-release/lean/Proverb/CoreSpec/JoinRelease.lean), not for merging). There the rule is proved sound for a small language with places, holds, known contents and joins:
an accepted program writes no held place, uses no hold that has ended, and what it claims of a content is true. The same file shows that
"some path released it" isn't enough. The small language has no loops, no parts of places and no holds through other holds. The full core has no such proof for any of its rules.

Without it, a borrow that is used in one branch ends after the whole `if`. Then the
`map.insert` above is refused, and the usual workarounds of Rust before 2018 come back.

### What a borrow ends with

After `bump(&mut n)`, the caller knows what `n` is. Today that is lost as soon as the reference is stored:

```proverb-loose
let s = Slot { r: &mut n };
*s.r = 42;
let p: @(n === 42) = _;     // refused today, and accepted by `refs.final`
```

An exclusive reference has two values: what it holds now, which each write changes, and what the borrow ends with, `final!(r)`. When the
reference is given up they are the same, and the owner of the place learns it. Creusot has the same two.

A function that returns a part relates the two finals:

```proverb-loose
fn first(p: &mut Pair) -> (r: &mut u32)
    gives(@(r === p.a), @(final!(p) === Pair { a: final!(r), b: p.b }))
```

**No code may use the final value early.** Otherwise a program could read it, and write that value plus one. For proof-only values
this matters too, since a proof-only field can be written. It isn't enough to make "the borrow `b` ended with `v`" a proposition that nobody can prove
too early. Our logic has choice ([logic.choice](../../spec/05-logic.md)), so it can define "the `v` for which that holds, or else 0" at any time. The program writes that value plus one, and then
proves that a number equals its successor.

So the fact isn't a proposition. Giving the reference up yields a permission, `Last<b, v>`, and the end of the block that lent the place
yields another, `Left<b, w>`. A trusted rule turns the two into the proof of `v === w`. Logic can't ask whether a permission exists. The value `v` exists only once
the permission does. The compiler makes and uses these, and a program sees only `final!`.

**Two references with equal values are two borrows.** Each borrow has an origin, which the permissions name. A reference's model leaves it out, so no proof can take one borrow for another because the values are
the same. `swap(&mut a, &mut b)` on two references exchanges their origins, and its contract speaks only of values. So after it nothing is known of what the two borrows end with, until a contract can speak of origins.

A method that lends a part may write elsewhere first. So the whole is known afterwards only as far as the method's contract says, except for plain fields.

The accepted rules `life.final` and `logic.final.pending` take another way: `final!(r)` is a term from the start, and may appear only in proofs and propositions. That can
be sound if the core tracks every term that depends on such a value, in every argument of every call, the predicate given to `witness` among them. The rules don't spell that out, and neither
is built. The permission needs no tracking, and leaves the core as it is.

**The same reference.** After `w.write(1)` on a `Writer { buf: &mut v }`, the method might have put another reference in `buf`. That is the ordinary way to use such a type, and nothing would be
known of `v` any more. So the compiler looks at the body: if it leaves a stored reference alone, the function's interface promises that the origin is the same, and the core checks the promise like any other. A program needn't write it. The price is that a change to
a body can take a fact from its callers, as with the compiled form below. The alternative is a promise that the author writes. A call of a trait's method on a type that the caller knows has a body to look at too. A call on a type parameter hasn't, and there the trait's method,
or the generic function, has to write the promise: `gives(@(alias!(final!(self), self)))`. `alias!(a, b)` says that the `&mut` in `a` and in `b` are the same borrows, whatever the values behind them. Without the promise, nothing is known.

A program may write `alias!` anywhere, also where the compiler would find the fact by itself. If it is written and can't be proved, that is an error. In the contract of a function it makes the promise a firm one: a change to the body that breaks it is then an error in the function, and not at its callers. If it isn't written, the compiler still tries, and says nothing when it finds no such fact.

The name fits because two `&'a mut` can't both be usable for one place. But it asks for more than the same address. After `let r = &mut *p;`, `r` is another borrow: `p` can write again when `r` has ended, so the two may
end with different values, and `alias!(r, p)` is false. Rust would call `r` an alias of `p`, so the documentation has to say this. `alias!` says nothing of `&`, whose value can't change.

`===` can't say this. On models it leaves out which borrow it is, and on snapshots it also asks for equal values. A loop needs the fact as an invariant. The reference that it began with is named by a snapshot of the value that holds it, since that has the origin in it:

```proverb-loose
let start = snap!(self);
let mut ok: @(alias!(self.buf, start.buf)) = _;
while .. { self.step(); ok = _; }
```

A rough count over 235 Rust crates found 339 structs that hold a `&mut` and 1,311 `&mut self` methods on them. About 24 of the methods, 2%, may put another reference there. Well over a third of the methods belong to a trait.

It has limits. Nothing is known of a place whose reference went into a `Vec`, was swapped, or was chosen by a branch. And a loop that replaces a reference on each pass, as a
walk along a list does, needs an invariant that says how the end of the current borrow gives the end of the first one: the elements already passed go back in front. By hand that works
([`w1_walk`](https://github.com/nikhilgarg28/proverb/tree/spike/one-reference/spikes/one-reference/final-values/w1_walk.prvb)). How to write it in a program is **undecided**.

### Compiled form

A reference that is only passed on is cheap to check today, because it isn't a value but a place that the call holds. `refs.lower` keeps that as a
matter of compilation, for functions whose signature and body both allow it. It isn't part of the language: no
program is accepted, refused or understood differently for it. If one is found, this RFC has a mistake.

An earlier version let the signature alone decide. The body of `fn largest(xs: &[u32]) -> &u32` that keeps the best so far in a local can't be compiled that way, so correct programs would have been refused.
The interface now records the form, so a change to a body can change it and recheck the callers. Results of trait methods and of function pointers, and results of functions with two references among their parameters, always have the general form, which costs more to check.

## What stays different from Rust

| | |
|---|---|
| A borrow kept from a branch or loop starts early | The three programs above. Also `kept = Some(&mut x)` in a loop that overwrites `kept` on each pass, and a write just before a `break` |
| Borrows of a group last equally long | After `r = &y` replaces `r = &x`, `x` is still borrowed while `r` is used |
| No shortening inside a type | `Vec<&'long T>` isn't a `Vec<&'short T>` |
| `Parser<'_>` can't be written `Parser` | |
| Capture lists | As everywhere in Proverb |
| Trait values | They stay `Any` and `Some`. `dyn Trait` isn't added. In `Any<\|S: Show + 'a\| -> Box<S>>`, the bound `'a` says that the hidden type names no other lifetime. So a value of a type parameter `T` can't become one, since `T`'s lifetimes aren't known. A `Some` in a result may hide a type with any lifetime of the signature, as `impl Trait` in Rust 2024, and nothing is written for it |
| A collection's own `Drop` | It says `#[attr(OnlyDrops(T))]` where Rust has the unstable `may_dangle`. Here it is checked |
| `&(C::SIZE / 2)` for a type parameter `C` | It is a computed value, and lasts to the end of the statement. In Rust `&C::SIZE` may last for `'static` |
| `&[]` of a type that isn't `Literal`, as `[String; 0]` | The same |
| A result from a constant or a handle | `fn name_of<'a>(f: Field) -> &'a str`, where Rust has `&'static str` |
| `alias!`, `final!` | Rust has no proofs |
| No `'static` | See [below](#calling-rust-crates) |
| A proof is a use | Rust has no proofs |

The reviews found most of these. There may be more.

## No public `Ref`

The owner asked whether Rust's lifetimes could be kept simple, with `Ref<k, T>` for code that wants more. That was considered and left out:

- Keeping lifetimes out of structs would be simpler. It rules out parsers, iterators and guards, which are the reason for this RFC.
- What `Ref` with a hand-held `Alive` could add is data that refers to itself, and borrows that begin in one function and end in another. Addresses with
  permissions ([chapter 9](../../spec/09-memory.md)) already do that.

So references are for what this RFC can check, and permissions for the rest. `Alive` is still in the core, so `Ref` can be made public later if a program needs it.

## Rules

| Rule | Examples |
|---|---|
| `refs.type` | `litmus-packages/references-with-lifetimes/struct-field.accept.json` |
| `refs.value` | `litmus-packages/references-with-lifetimes/array-of-a-parameter.reject.json`, `litmus-packages/references-with-lifetimes/borrow-of-an-atomic-static.accept.json`, `litmus-packages/references-with-lifetimes/called-as-today.accept.json`, `litmus-packages/references-with-lifetimes/comparing-references.accept.json`, `litmus-packages/references-with-lifetimes/constant-for-any-lifetime.accept.json`, `litmus-packages/references-with-lifetimes/constant-of-a-type-parameter.reject.json`, `litmus-packages/references-with-lifetimes/fact-about-a-captured-reference.reject.json`, `litmus-packages/references-with-lifetimes/loop-writes-through.reject.json`, `litmus-packages/references-with-lifetimes/name-is-the-reference.accept.json`, `litmus-packages/references-with-lifetimes/pattern-through-a-reference.accept.json`, `litmus-packages/references-with-lifetimes/reference-for-a-value.reject.json`, `litmus-packages/references-with-lifetimes/sibling-proof-after-write.reject.json`, `litmus-packages/references-with-lifetimes/write-through.accept.json`, `litmus-packages/references-with-lifetimes/write-without-star.reject.json` |
| `refs.lifetime` | `litmus-packages/references-with-lifetimes/constant-for-any-lifetime.accept.json`, `litmus-packages/references-with-lifetimes/from-self.accept.json`, `litmus-packages/references-with-lifetimes/lifetime-left-out.reject.json`, `litmus-packages/references-with-lifetimes/lifetime-shown.accept.json`, `litmus-packages/references-with-lifetimes/result-of-two.reject.json`, `litmus-packages/references-with-lifetimes/struct-field.accept.json`, `litmus-packages/references-with-lifetimes/two-parts-returned.accept.json` |
| `refs.alive` | `litmus-packages/references-with-lifetimes/call-is-alive.accept.json`, `litmus-packages/references-with-lifetimes/lifetime-of-a-trait-method.accept.json`, `litmus-packages/references-with-lifetimes/part-behind-self.accept.json`, `litmus-packages/references-with-lifetimes/shorter-from-a-field.accept.json`, `litmus-packages/references-with-lifetimes/shorter-result-keeps-the-longer.reject.json`, `litmus-packages/references-with-lifetimes/shorter-result-then-write.accept.json`, `litmus-packages/references-with-lifetimes/struct-field.accept.json`, `litmus-packages/references-with-lifetimes/trait-lends-through-self.accept.json` |
| `refs.alive.trait` | `litmus-packages/references-with-lifetimes/bound-on-an-associated-type.accept.json`, `litmus-packages/references-with-lifetimes/boxed-with-a-lifetime.accept.json`, `litmus-packages/references-with-lifetimes/closed-refuses-a-borrow.reject.json`, `litmus-packages/references-with-lifetimes/closure-over-a-generic-value.accept.json`, `litmus-packages/references-with-lifetimes/drop-calls-a-method.accept.json`, `litmus-packages/references-with-lifetimes/drop-is-a-use.reject.json`, `litmus-packages/references-with-lifetimes/dropped-by-generic-code.accept.json`, `litmus-packages/references-with-lifetimes/generic-over-a-reference.accept.json`, `litmus-packages/references-with-lifetimes/lifetime-of-a-trait-method.accept.json`, `litmus-packages/references-with-lifetimes/supertrait.accept.json`, `litmus-packages/references-with-lifetimes/trait-lends-through-self.accept.json`, `litmus-packages/references-with-lifetimes/trait-reads-through-self.accept.json` |
| `refs.closure` | `litmus-packages/references-with-lifetimes/closure-kept.accept.json`, `litmus-packages/references-with-lifetimes/closure-outlives-its-borrow.reject.json`, `litmus-packages/references-with-lifetimes/closure-over-a-generic-value.accept.json`, `litmus-packages/references-with-lifetimes/closure-over-a-reference.accept.json`, `litmus-packages/references-with-lifetimes/fact-about-a-captured-reference.reject.json`, `litmus-packages/references-with-lifetimes/lifetime-for-each-call.accept.json` |
| `refs.fn-pointer` | `litmus-packages/references-with-lifetimes/pointer-for-one-lifetime.reject.json`, `litmus-packages/references-with-lifetimes/pointer-to-an-accessor.accept.json`, `litmus-packages/references-with-lifetimes/pointer-with-a-view.accept.json` |
| `refs.fn-pointer.extern` | `litmus-packages/references-with-lifetimes/callback-returns-a-reference.accept.json`, `litmus-packages/references-with-lifetimes/context-with-a-borrow-kept.reject.json`, `litmus-packages/references-with-lifetimes/context-with-a-borrow.accept.json`, `litmus-packages/references-with-lifetimes/lifetime-of-an-import-in-a-callback.reject.json` |
| `refs.end` | `litmus-packages/references-with-lifetimes/ends-in-a-branch.accept.json`, `litmus-packages/references-with-lifetimes/ends-in-both-branches.accept.json`, `litmus-packages/references-with-lifetimes/name-ends.accept.json`, `litmus-packages/references-with-lifetimes/used-after-the-branch.reject.json`, `litmus-packages/references-with-lifetimes/write-after-last-use.accept.json`, `litmus-packages/references-with-lifetimes/write-before-last-use.reject.json` |
| `refs.use` | `litmus-packages/references-with-lifetimes/drop-calls-a-method.accept.json`, `litmus-packages/references-with-lifetimes/drop-in-a-vector.reject.json`, `litmus-packages/references-with-lifetimes/drop-is-a-use.reject.json`, `litmus-packages/references-with-lifetimes/proof-is-a-use.reject.json`, `litmus-packages/references-with-lifetimes/shorter-result-keeps-the-longer.reject.json`, `litmus-packages/references-with-lifetimes/shorter-result-then-write.accept.json`, `litmus-packages/references-with-lifetimes/vector-of-references.accept.json`, `litmus-packages/references-with-lifetimes/without-drop.accept.json`, `litmus-packages/references-with-lifetimes/write-after-last-use.accept.json`, `litmus-packages/references-with-lifetimes/write-before-last-use.reject.json` |
| `refs.share` | `litmus-packages/references-with-lifetimes/caller-and-local.accept.json`, `litmus-packages/references-with-lifetimes/inner-block.accept.json`, `litmus-packages/references-with-lifetimes/inner-local.reject.json`, `litmus-packages/references-with-lifetimes/kept-by-a-bound.reject.json`, `litmus-packages/references-with-lifetimes/largest-in-a-loop.accept.json`, `litmus-packages/references-with-lifetimes/other-parameter-is-free.accept.json`, `litmus-packages/references-with-lifetimes/two-borrows-write.reject.json`, `litmus-packages/references-with-lifetimes/two-borrows.accept.json`, `litmus-packages/references-with-lifetimes/two-from-the-caller.accept.json` |
| `refs.early` | `litmus-packages/references-with-lifetimes/choice-by-comparing.accept.json`, `litmus-packages/references-with-lifetimes/cursor-in-a-loop.accept.json`, `litmus-packages/references-with-lifetimes/kept-from-a-branch.accept.json`, `litmus-packages/references-with-lifetimes/kept-from-a-loop-local.accept.json`, `litmus-packages/references-with-lifetimes/largest-in-a-loop.accept.json`, `litmus-packages/references-with-lifetimes/other-branch-writes.reject.json`, `litmus-packages/references-with-lifetimes/two-branches-exclusive.accept.json`, `litmus-packages/references-with-lifetimes/written-in-the-loop.reject.json` |
| `refs.shorter` | `litmus-packages/references-with-lifetimes/assignment-borrows-again.accept.json`, `litmus-packages/references-with-lifetimes/caller-and-local.accept.json`, `litmus-packages/references-with-lifetimes/exclusive-as-shared.accept.json`, `litmus-packages/references-with-lifetimes/lookup-then-part.accept.json`, `litmus-packages/references-with-lifetimes/part-then-whole.accept.json`, `litmus-packages/references-with-lifetimes/shorter-from-a-field.accept.json`, `litmus-packages/references-with-lifetimes/shorter-returned.reject.json`, `litmus-packages/references-with-lifetimes/two-from-the-caller.accept.json`, `litmus-packages/references-with-lifetimes/two-parts.accept.json` |
| `refs.part` | `litmus-packages/references-with-lifetimes/cursor-in-a-loop.accept.json`, `litmus-packages/references-with-lifetimes/dependent-field.reject.json`, `litmus-packages/references-with-lifetimes/from-self.accept.json`, `litmus-packages/references-with-lifetimes/kept-from-a-loop-local.accept.json`, `litmus-packages/references-with-lifetimes/lookup-then-part.accept.json`, `litmus-packages/references-with-lifetimes/part-behind-self-kept.accept.json`, `litmus-packages/references-with-lifetimes/part-behind-self.accept.json`, `litmus-packages/references-with-lifetimes/part-returned-then-whole.reject.json`, `litmus-packages/references-with-lifetimes/result-through-a-local.accept.json`, `litmus-packages/references-with-lifetimes/shared-behind-exclusive.reject.json`, `litmus-packages/references-with-lifetimes/two-parts-returned.accept.json` |
| `refs.final` | `litmus-packages/references-with-lifetimes/accessor-writes-elsewhere.reject.json`, `litmus-packages/references-with-lifetimes/alias-from-two-promises.accept.json`, `litmus-packages/references-with-lifetimes/alias-written-and-false.reject.json`, `litmus-packages/references-with-lifetimes/alias-written-by-hand.accept.json`, `litmus-packages/references-with-lifetimes/equal-values-are-not-one-borrow.reject.json`, `litmus-packages/references-with-lifetimes/final-after-a-method-that-replaces.reject.json`, `litmus-packages/references-with-lifetimes/final-after-a-method.accept.json`, `litmus-packages/references-with-lifetimes/final-after-a-struct.accept.json`, `litmus-packages/references-with-lifetimes/final-after-a-trait-s-method.reject.json`, `litmus-packages/references-with-lifetimes/final-in-a-vector.reject.json`, `litmus-packages/references-with-lifetimes/final-is-the-last-write.reject.json`, `litmus-packages/references-with-lifetimes/final-of-a-kept-reference.reject.json`, `litmus-packages/references-with-lifetimes/final-of-a-part.accept.json`, `litmus-packages/references-with-lifetimes/final-of-a-payload.accept.json`, `litmus-packages/references-with-lifetimes/final-too-early.reject.json`, `litmus-packages/references-with-lifetimes/final-with-a-part-kept.reject.json`, `litmus-packages/references-with-lifetimes/frozen.accept.json`, `litmus-packages/references-with-lifetimes/promise-without-a-reference.accept.json`, `litmus-packages/references-with-lifetimes/swapped-references.reject.json`, `litmus-packages/references-with-lifetimes/two-borrows-are-no-alias.reject.json`, `litmus-packages/references-with-lifetimes/two-finals.accept.json` |
| `refs.final.rules` | `litmus-packages/references-with-lifetimes/accessor-writes-elsewhere.reject.json`, `litmus-packages/references-with-lifetimes/dependent-field.reject.json`, `litmus-packages/references-with-lifetimes/equal-values-are-not-one-borrow.reject.json`, `litmus-packages/references-with-lifetimes/final-after-a-method-that-replaces.reject.json`, `litmus-packages/references-with-lifetimes/final-after-a-method.accept.json`, `litmus-packages/references-with-lifetimes/final-after-a-struct.accept.json`, `litmus-packages/references-with-lifetimes/final-after-a-trait-s-method.reject.json`, `litmus-packages/references-with-lifetimes/final-is-the-last-write.reject.json`, `litmus-packages/references-with-lifetimes/final-of-a-payload.accept.json`, `litmus-packages/references-with-lifetimes/frozen.accept.json`, `litmus-packages/references-with-lifetimes/part-behind-self-kept.accept.json`, `litmus-packages/references-with-lifetimes/swapped-references.reject.json`, `litmus-packages/references-with-lifetimes/two-finals.accept.json` |
| `refs.lower` | `litmus-packages/references-with-lifetimes/called-as-today.accept.json`, `litmus-packages/references-with-lifetimes/other-parameter-is-free.accept.json`, `litmus-packages/references-with-lifetimes/result-through-a-local.accept.json` |
| `core.check.join.release` | `litmus-packages/references-with-lifetimes/ends-in-a-branch.accept.json`, `litmus-packages/references-with-lifetimes/ends-in-both-branches.accept.json` |
| `core.check.fn-address.lifetime` | `litmus-packages/references-with-lifetimes/pointer-for-one-lifetime.reject.json`, `litmus-packages/references-with-lifetimes/pointer-to-an-accessor.accept.json`, `litmus-packages/references-with-lifetimes/pointer-with-a-view.accept.json` |

`refs.type` has only accepted examples, because it says what a type means and refuses nothing itself. `refs.lower` has only accepted ones, since it may not refuse
a program. So has `refs.alive`, since a program can't leave out what it doesn't write.
**`core.check.join.release`, which changes what is trusted, has no refused example here.** No source
program can release a hold on one path only, since the compiler places the releases. The trial in the Lean model has 22 programs in the core's own form,
13 of them refused. They would come with the rule.

All 106 examples are paper examples. `litmus-packages/loop-labels/lifetime.reject.json`, of
[RFC 0097](0097-loop-labels.md), wants `'a` refused as a lifetime. That RFC isn't accepted, and its labels are
told from lifetimes by the `:` after them.

## What has been run

Two trials, both with today's `Ref` in place of new syntax:
[`spikes/borrow-ends`](https://github.com/nikhilgarg28/proverb/tree/spike/borrow-ends/spikes/borrow-ends) and
[`spikes/one-reference`](https://github.com/nikhilgarg28/proverb/tree/spike/one-reference/spikes/one-reference).

- **Ends of borrows.** 39 of 41 programs came out as intended, among them a parser, a
  map lookup and two list walks without `using`. The other two are the misses that `refs.share` and
  `refs.early` are for. Of the 37 that have a Rust version, 35 agree with rustc: it accepts the two
  misses.
- **Existing programs.** Of the 115 litmus programs with `using`, every accepted one is still
  accepted. One refused program gets another error code.
- **The rule for joins.** The core checker's tests pass with it, and five broken programs
  are refused, one of them by the new rule itself.
- **Groups and earlier starts, by hand.** 27 programs have the borrows where these rules put them, and all came out as intended.
- **Shorter lifetimes, by hand.** The method with two borrows of `self` runs. *Shorten* is accepted in a signature and refused the wrong way round. The
  compiler can't lend an `Alive` yet, so no whole program used it.
- **The final value, by hand.** With `Last` as a permission, the owner proves what the place holds after the reference went through a call, a struct
  and an `Option`. A wrong value is refused. In this trial `Left` was missing: a trusted function stood in for *Give back* and *Agree*. One program that should pass
  doesn't, because the proof search doesn't find the last step.
- **Origins, by hand** ([`final-values`](https://github.com/nikhilgarg28/proverb/tree/spike/one-reference/spikes/one-reference/final-values)). With *Borrow*, *Give up*, *Give back* and *Agree* as trusted functions that name origins, the owners of two places borrowed at once both know their values. So does the owner after
  two calls of a method that writes through a stored reference, given the promise that the origin is the same. Exchanged origins, exchanged values and a missing or false promise are all refused. A function that returns a part, by *Split* for one type, proves what the whole ends with.
  Its caller stops at a missing feature of the compiler (P0300), and one more correct program at the proof search. A loop that calls the method on each pass works too, if it keeps the fact that the origin is the same.
  The trial states that fact, and the compiler would have to add it. A walk along a list that sets each element to 0 proves the sum of the final list, and is refused if it writes 1 or claims another sum. There, nothing checks which variant the list has when it is split. **Not tried:** *Freeze*, *Return*, *Through*, and `final!` in the source.
- **`Live`, by hand** ([`spike/references`](https://github.com/nikhilgarg28/proverb/tree/spike/lean-drop-lifetimes/spike/references)). A slice of `std` was written with the permissions spelled out: copies and comparisons of `Option` and of pairs, an iterator with `Map`, `Filter` and `Take`,
  and closures that borrow. It runs over references. The step to the `Live` of an associated type works in each adapter. Leaving a permission out, taking the wrong one, and using a value after its borrow are all refused (seven programs).
  A tuple whose parts come in another order can't be lent as one, so the step yields the parts separately. The two errors of the compiler itself (P0907) that an earlier trial met have nothing to do with references. A field whose type is an associated type, as `x: I::Item`,
  can't be used at a concrete type yet. And a field of a place whose type is an associated type gives a core program that the checker refuses. The code that the compiler writes for `Live` would meet the second, so it has to be fixed first.
- **Letting a value go.** It needs no new rule in the core. In the Lean model, twelve cases with a `Drop` that needs `Alive<k>` come out right ([`DropLifetimeLitmus`](https://github.com/nikhilgarg28/proverb/tree/spike/lean-drop-lifetimes/lean/Proverb/CoreSpec/DropLifetimeLitmus.lean)): such a value can go only with the permission of its own borrow, in generic code as well,
  and one whose `drop` doesn't read the borrow can go after it. The same kind of programs, with `Option`, `Box` and `Vec`, come out right in today's compiler. The attribute `OnlyDrops` itself hasn't been built.
- **The rules for final values, in Lean** ([`FinalValues`](https://github.com/nikhilgarg28/proverb/tree/spike/lean-drop-lifetimes/lean/Proverb/CoreSpec/FinalValues.lean)). A small machine has a step for each rule of `refs.final.rules` except *Shorten*, which makes no final value. It is proved that whenever `Last<b, v>` and `Left<b, w>` both exist, `v` is `w`, that the permission of
  *Split*, *Through* and *Return* gives a value of which the promise holds, and that nothing gives a `Last` while a part is still in hand. A program shows that *Give up* without `Alive` would be wrong. The proof takes for granted what the core's holds give today, that nothing else writes a borrowed place. It doesn't cover `alias!`, how the compiler finds that two references
  are the same, or structs with a field that another field's type mentions.
- **Speed.** Finding the ends took 1.5 µs for a function with references that are stored. For a generated program of 3,000 small functions, front end to core, a function took 57 µs
  if its references were only passed, and 190 µs if they were `Ref`s. No much cheaper form was found. Three calls for each borrow in place of five, and leaving out the fact about the borrowed value, each save about a tenth. The rest is spread over many small steps.

**Not tried at all:** the syntax, `*x` in existing code, function pointers with lifetimes in the compiler (the rule has only a proof in Lean), trait values with a lifetime, `OnlyDrops`, and all of
it built into the compiler or used on the real `std`. The compiler doesn't choose groups, earlier starts or shorter lifetimes yet.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two built-in types replace `Ref`, `RefMut` and the modes. An interface shows lifetimes, and records the compiled form of each function |
| Contracts, logic and proofs | Contracts read as today. `final!` works for every exclusive reference. A proof that mentions a reference is a use of it |
| Ownership and permissions | `Alive`, `Dead` and holds stay in the core. `using` stays for locks, memory blocks and other scopes |
| Erasure and runtime behavior | None. A reference is an address. The earlier start of a borrow may take an address on a path that doesn't use it |
| Modules, compilation and caching | One more walk for each function body. A body that changes its function's compiled form makes the callers be checked again |
| C interoperability | None |
| Mixed crates | Signatures are the same in both languages |
| Calls | Borrows by arguments start when the call is entered ([RFC 0224](https://github.com/nikhilgarg28/proverb/pull/1186), draft) |
| Threads | `Closed` refuses a value with a borrow, as now, and says that its `Live` is `()` |
| Diagnostics | P0307 shows the borrow, the conflicting use and the later use that keeps the borrow going. If a borrow started early, it names the `if` or loop. No message mentions `Alive` or `Live`. P0005, for `'a`, goes |
| Trust model and Lean model | The core gets the rule for joins and the one for function pointers, both in the Lean model first. `std::lifetime` gets the trusted rules of `refs.final.rules`. The walk that finds the ends, the groups and `Live` aren't trusted: a mistake there can refuse a good program, and the core refuses a bad one. This rests on a `Drop` borrowing its type's `Ends` in the core as well. That needs no third change: the core's `drop` exists only for types whose drop asks for nothing, and any other value goes by a call of its `Drop::drop` with the permission (tried in the Lean model) |

## Calling Rust crates

The owner said on 2026-12-31 that the work on Rust starts with calling Rust crates from Proverb. It can start with `Ref` as it is. What it would need from this RFC:

- **`&'static T`** is common in Rust. For text and constant tables, `Static<T>` ([RFC 0052](0052-static-data.md)) already is such a reference. A
  `&'static Mutex<u32>`, or any other from `Box::leak`, has no form here or today. That is **undecided**, and the work on calling
  crates will show how often it comes up. A bound `T: 'static` is Proverb's `T: Closed`
  ([gen.any.closed](../../spec/23-trait-values.md)).
- **Bounds such as `'a: 'b`** have no form here. A Rust function that has one can be called if the two
  lifetimes are made one, which is stricter than Rust and safe.
- **Bounds that let a function keep a reference.** `fill<'a, V: Extend<&'a u32>>(v: &mut V, x: &'a u32)` may keep `x`. The signature says so, and `refs.lower` counts bounds because with a Rust function
  nobody checks the body. A Rust function always has the general form.
- **Panics.** In that first step a Rust panic is meant to end the program. So no borrow has to end on that path. If
  unwinding comes, `refs.end` would have to say what happens.

## Alternatives

- **Today's design.** `Ref` in the library, with `using`. It needs no change to the core, and what
  a borrow covers can be seen as a block. It costs the nesting and the two systems.
- **Two kinds of reference**, as in the earlier draft. Existing bodies would stay as they are. A reader would have to know which kind a reference is.
- **The final value as a term**, as `life.final` has it. A relation between finals could then be used before the borrow ends, inside proofs. The core would have to
  track what depends on it, which is more to trust.
- **A `Live` for each trait.** It needs further rules for supertraits, associated types and `Drop`, and two of them run into limits of the core.
- **`Needs` written by hand for each trait.** No hidden type. A trait whose author didn't think of references couldn't be implemented for a type that has one.
- **References in the core.** It would check each borrow in one step. There would be more rules to trust and to prove.
- **Rust's borrow checker.** It solves constraints between lifetimes, and accepts more programs. Its answer is trusted in Rust. Here it would still have to be turned into holds
  that the core accepts, and the core can't express some of them.
- **A core rule for a hold on some paths only.** It would allow a borrow kept from a branch
  with no earlier start. The core would have to track holds that may or may not be in force, which is
  a larger change to what is trusted than the rule for joins.

## Prior art

Rust's [non-lexical lifetimes](https://rust-lang.github.io/rfcs/2094-nll.html) end borrows
after their last use and solve constraints at each point of a function. The rules for leaving
out lifetimes follow [Rust's](https://doc.rust-lang.org/reference/lifetime-elision.html), with
`'_` always required in paths, which Rust has as the lint `elided_lifetimes_in_paths`. The two values of an exclusive reference are those of
[Creusot](https://github.com/creusot-rs/creusot), which writes the second one `^r`. `Live` plays the part of Rust's rule that a type's lifetimes outlive every call on it.

## Unresolved questions

None for the owner. The six choices named in the summary are made.

Left for later: `'static`, bounds between lifetimes that a signature writes out, invariants for a loop that walks along a list by exclusive references, and shortening inside a type.

The build goes in this order. The first step can still change the design:

1. The two core rules in the Lean model, with programs that they accept and refuse, and the two bugs of the compiler named under "What has been run". The rule for joins has been tried there, and the one for pointers has a proof but no programs.
2. The core checker's rules, and `Live`.
3. The syntax, and the walk that ends borrows. Then groups, earlier starts and shorter lifetimes, with the examples here and the trials' programs as tests.
5. Function pointers and closures.
6. `std` and existing code move to `*x` and the new types, in pull requests of their own. `Ref`, `RefMut`, `lend` and
   `lend_mut` go last.

After step 4 the trial's comparison runs again: every accepted program must still be accepted, and
checking must not get slower.
