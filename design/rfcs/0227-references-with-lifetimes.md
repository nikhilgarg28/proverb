# RFC 0227: References with lifetimes

- **Status:** draft
- **Issue:** issues/references-with-lifetimes.md
- **Supersedes:** none

## Summary

References could be stored, and written as in Rust: `&'a T` in a struct, `Option<&T>` as a
result. A borrow would end after its last use, and no `using` block would be needed for it.
Functions whose references are not stored would stay as they are.

This draft proposes one answer to each question. **The owner has accepted none of
them.** Two matter most and are **open**: whether to adopt Rust's references at all, and a new
rule in the core about holds at a join, which changes what is trusted. All six are listed in
[the issue](../../issues/references-with-lifetimes.md).

The RFC would change these accepted choices. The last column of the
[patch table](../../spec/227-proposed-references.md#applying-the-patch) has the rest.

- A borrow is not a value, and `&T` is not a type (`values.second-class`, `values.modes.syntax`).
- Only an explicit block lends (`ops.receiver.only`). This reverses
  [a decision of 2026-12-20](../decisions/explicit-lending.md), for borrows and not for other scopes.
- An alias lasts to the end of its block (`values.alias.extent`). At least six decided examples that are
  refused today would be accepted. The chapter lists them.
- `&Alive` is always written (`life.alive-explicit`), also for a closure (`fn.capture.all`).
- Only `using` makes a lifetime ([RFC 0145](0145-one-lifetime-per-block.md)).

Nothing here is built. A [trial](#what-has-been-run) of the central part, finding where
borrows end, ran in a changed compiler that isn't meant to be merged.

## Motivation

A parser that keeps the text it reads is written today with a lifetime parameter, a
library type, a permission on each method and a block around its use:

```proverb-loose
struct Parser<k: Lifetime> { text: Ref<k, [u8]>, at: usize }

impl<k: Lifetime> Parser<k> {
    fn next(&mut self) -> Option<Ref<k, [u8]>> needs(&Alive<k>) { .. }
}

using text.lend() as r {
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

let mut p = Parser { text: &text, at: 0 };
```

There are three reasons to want it.

- **Nesting.** Each `using` is a level of nesting, and has to be placed by hand where the
  borrow should end. "Look up a key, and insert it if it is missing" can't be written with
  one block, since the insertion has to come after the block and the lookup is inside.
- **Two systems.** `&T` and `Ref<k, T>` do the same job by different rules. A function that
  takes the first can't be given to code that stores the second.
- **Rust.** Agents know Rust's references well, and code that moves between the languages
  would keep its signatures ([RFC 0226](0226-mixed-crates.md)). That RFC doesn't depend on this
  one: it works with `Ref`, and gets simpler rules if this is accepted.

What stays Proverb's is the rest: the values behind references are known to proofs, and the
core checks each borrow again, so the part of the compiler that finds where they end isn't trusted.

## Design

### Direct and stored references

Most references in a program only pass a place to a function. These are cheap to check,
and a proof knows which place they mean. They keep their form and meaning, and the
signature alone says which ones they are (`refs.direct`):

| Signature | References |
|---|---|
| `fn len(x: &Text) -> usize` | direct |
| `fn name(p: &Person) -> &str` | direct; the result is a place in `p`, as for any accessor today |
| `fn longest(x: &str, y: &str) -> &str` | direct, also with `'a` written on each |
| `fn split(p: &mut Pair) -> (&mut u32, &mut u32)` | direct |
| `fn get(&self, key: &K) -> Option<&V>` | `self` and the result are stored, `key` is direct |
| `fn next(&mut self) -> Option<&'a [u8]>` in `impl<'a> Parser<'a>` | `self` is direct, the result is stored |

So a reference is stored if its lifetime occurs anywhere else than on a whole parameter or a returned place:
inside another type, or in a bound. A caller has to know that `fill<'a, V: Extend<&'a u32>>(v: &mut V, x: &'a u32)`
may keep `x`. In an implementation, the trait's signature decides. Every accessor of today stays one. The place that an accessor returns keeps all places that its
arguments borrowed, as today, where Rust keeps only those with the lifetime of the result.
RFC 0226 has nearly the same rule for Rust's signatures. The one difference is that it makes the references of `longest` stored.

In a body, `let r = &p;` names a place, as today. Everywhere a value is needed, such as
`Some(&p)`, a field or a `let mut`, `&p` is a stored reference. A direct reference `r` can be
stored too, as `Some(&r)`, because it stands for a place and that place can be lent. `Some(r)` has the
value in it, as today.

A stored reference is today's `Ref` or `RefMut` with a new spelling. Its type, models,
trusted rules and compiled form are the same.

**Open: writing.** Through a stored `&mut`, `r.* = e` writes the referent, and `r = e`
replaces the reference, as Rust's `*r = e` and `r = e` do. Direct ones keep `x = e`. Rust's
spelling for both would change nearly every function with an `&mut` parameter.

### Lifetimes

`'a` names a value of the logical type `Lifetime`. Leaving it out works as in Rust, except
that a type is never written without its lifetimes: `Parser<'_>`, not `Parser`. A reader
can then see from a signature that something is borrowed.

**Open: `&Alive`.** A function with a stored `&'a T` in its signature would need `&Alive<'a>`
without saying so (`refs.alive`). The lifetime in the signature already says that the
function may read through it. The permission
stays part of the contract that a caller has to meet.

The lifetimes in the header of a trait's implementation are the exception, since the contract is the trait's. A trait whose methods may read
through a reference says so with `type Needs`, as `Iterator` and `Deref` do today. For a trait without
one, `impl<'a> Show for View<'a>` can't read through the `&'a` in it, which Rust allows.

A closure over a stored reference gets `&Alive` in its `needs` block, not as something it captures. The difference
matters: `filter` can't keep a closure that captures a borrow. With `needs(&Alive<k>)` written, this runs today.

Not included: `'static`, `'a: 'b` between two parameters, lifetimes in `dyn` types, and
`for<'a>`. RFC 0226 leaves the same ones out.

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

- **Proofs.** A proof that mentions a stored reference keeps the borrow going. Such a
  proof disappears before the program runs, so Rust has no such case. Without the rule, the compiler
  would have to say what a proof about an ended borrow means. A fact about the borrowed
  place itself stays known after the borrow.
- **`Drop`.** A value whose `Drop` reads what it borrowed keeps the borrow to the end of its
  scope. The type says so already: such a `Drop` has `type Needs = Alive<'a>`
  ([RFC 0049](0049-drop-contracts.md)). A `Drop` that needs nothing can't read the borrow, and keeps
  nothing going. Rust can't tell the two apart, and assumes the first.

### Two borrows with one lifetime

```proverb-loose
let r = larger(&x, &y);     // fn larger<'a>(x: &'a u32, y: &'a u32) -> Option<&'a u32>
```

Each borrow in the trial had a lifetime of its own, so this was refused. By `refs.share`,
borrows whose lifetimes must be equal form a group. The compiler already works out that the
two are equal when it checks the types. The group's lifetime begins before the first of its
borrows, and all of them last until the last use of any.

The lifetime begins where all locals that name it can see it. That also covers a borrow made
in an inner block and kept outside of it.

The price is that all borrows of a group last equally long, where Rust can let one end earlier.
A program can say that it wants a shorter one (`refs.shorter`):

```proverb-loose
fn f<'a>(name: &'a str, others: &mut Vec<&'a str>) {
    let local = make();
    let r = longest(&'_ name.*, &local);    // `'_`: a lifetime of its own, not `'a`
    ..
}
```

**Open:** Rust does this by itself. I propose that the program says it, and that the error
for `longest(name, &local)` suggests it. Without the `'_`, a reference to a part keeps
the lifetime of the whole (`refs.part`), which is what a getter that returns `Some(&self.name)` needs. Choosing it automatically would make the result
depend on the order in which types are checked, or need the constraints
that `refs.end` avoids.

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
same lifetime, and is already trusted. The core needs no rule for this.

The compiler would write the selector that `project_ref` needs. Written by hand for a struct
of three fields, it took 25 lines, and those prove nothing about the value of the part.

What it costs is that the place is protected from the earlier start. Rust accepts these, and
they would be refused:

```proverb-loose
if c { kept = Some(&n); } else { n = 1; }       // `n` is written in the other branch
if c { n = 42; kept = Some(&n); }               // or in the same one, before the borrow
while .. { xs[i] = 1; kept = Some(&xs[i]); .. } // or in the loop, before the borrow
```

The error names the write, the borrow and the `if`. The remedy for the second is to write
`n` before the `if`. For the third it is to declare `kept` inside the loop, if no pass needs what an earlier one
kept. The first needs a copy or a different order.

### The rule for joins (open)

Today, the holds after an `if` are those before it. When a borrow from before the `if` ends inside
its branches, that isn't so. The proposed rule (`core.check.join.release`): a hold that every
path to the join released isn't in force after it. One that only some paths released is an
error, as today.

This is a change to the checker that everything else relies on. In the trial it took about 50
lines there. The argument for it is short: after the join, the program has a hold less
on every path, and the place is what those paths left. That isn't a proof. The Lean model would
have the rule, and its proofs, before the compiler has.

Without it, a borrow that is used in one branch ends after the whole `if`. Then the
`map.insert` above is refused, and the usual workarounds of Rust before 2018 come back.

### What proofs know

Reading is as today: a stored `&T` has the model that its referent had when it was
borrowed. For a stored `&mut T`, nothing is known of the place after the borrow ends:

```proverb-loose
let mut slot = Some(&mut n);
match slot { Some(mut r) => { r.* = 42; } None => {} }
let p: @(n === 42) = _;     // refused
```

That is also so for `lend_mut` today, and `life.final`, which would help, isn't built. Direct
`&mut` parameters don't have the problem, which is another reason to keep the two forms.

### What Rust accepts and this doesn't

rustc 1.101 accepts each of these:

| Program | What to write instead |
|---|---|
| The three above, with a write between the start of a branch or loop and the borrow | As said there |
| `kept = Some(&mut x)` in a branch, and `x` written in the other | Write before the `if`, or copy |
| `kept = Some(&mut x)` in a loop that overwrites `kept` on each pass | Declare `kept` in the loop |
| `let i = *self.ix.get(k)?; self.v.get_mut(i)` in a method that returns `Option<&mut T>`. The first call uses up `self.ix` | `(&'_ self.ix).get(k)` |
| A borrow used in a loop, and the place written just before a `break` | Write after the loop |
| `r = &y` after a last use of `r = &x`, and then a write to `x` | A new `let` in place of the assignment |
| A long-lived and a short-lived reference passed as one lifetime | `&'_ r.*` for the first |
| `kept = Some(&larger(&x, &y))` in a branch, for an accessor of two places | Call it before the `if` |
| `&mut p.a` stored, with `p` an exclusive stored reference, and `p.b` used after | `&'_ mut p.a` |
| `&mut p.a` and `&mut p.b` returned together, for the same `p` | `split_mut`, which exists |
| A trait's method that reads through a reference in `Self` | `type Needs` in the trait |
| A stored `&mut` in a binding without `mut`, written through | `mut` |

The review of this RFC found most of these. There may be more. The one with `self.ix` will be met often, and is the
strongest argument for letting the compiler shorten by itself.

## Rules

| Rule | Examples |
|---|---|
| `refs.type` | `litmus-packages/references-with-lifetimes/struct-field.accept.json` |
| `refs.lifetime` | `litmus-packages/references-with-lifetimes/from-self.accept.json`, `litmus-packages/references-with-lifetimes/lifetime-left-out.reject.json`, `litmus-packages/references-with-lifetimes/lifetime-shown.accept.json`, `litmus-packages/references-with-lifetimes/result-of-two.reject.json`, `litmus-packages/references-with-lifetimes/struct-field.accept.json`, `litmus-packages/references-with-lifetimes/two-parameters.accept.json`, `litmus-packages/references-with-lifetimes/two-results.accept.json` |
| `refs.direct` | `litmus-packages/references-with-lifetimes/direct-as-today.accept.json`, `litmus-packages/references-with-lifetimes/from-self.accept.json`, `litmus-packages/references-with-lifetimes/kept-by-a-bound.reject.json`, `litmus-packages/references-with-lifetimes/name-then-store.accept.json`, `litmus-packages/references-with-lifetimes/two-parameters.accept.json`, `litmus-packages/references-with-lifetimes/two-results.accept.json`, `litmus-packages/references-with-lifetimes/value-of-a-name.reject.json` |
| `refs.write` | `litmus-packages/references-with-lifetimes/direct-as-today.accept.json`, `litmus-packages/references-with-lifetimes/write-through.accept.json`, `litmus-packages/references-with-lifetimes/write-without-star.reject.json` |
| `refs.alive` | `litmus-packages/references-with-lifetimes/call-is-alive.accept.json`, `litmus-packages/references-with-lifetimes/closure-over-a-reference.accept.json`, `litmus-packages/references-with-lifetimes/struct-field.accept.json`, `litmus-packages/references-with-lifetimes/trait-with-needs.accept.json`, `litmus-packages/references-with-lifetimes/trait-without-needs.reject.json` |
| `refs.end` | `litmus-packages/references-with-lifetimes/ends-in-a-branch.accept.json`, `litmus-packages/references-with-lifetimes/ends-in-both-branches.accept.json`, `litmus-packages/references-with-lifetimes/name-ends.accept.json`, `litmus-packages/references-with-lifetimes/used-after-the-branch.reject.json`, `litmus-packages/references-with-lifetimes/write-after-last-use.accept.json`, `litmus-packages/references-with-lifetimes/write-before-last-use.reject.json` |
| `refs.use` | `litmus-packages/references-with-lifetimes/drop-is-a-use.reject.json`, `litmus-packages/references-with-lifetimes/drop-that-does-not-read.accept.json`, `litmus-packages/references-with-lifetimes/proof-is-a-use.reject.json`, `litmus-packages/references-with-lifetimes/without-drop.accept.json`, `litmus-packages/references-with-lifetimes/write-after-last-use.accept.json`, `litmus-packages/references-with-lifetimes/write-before-last-use.reject.json` |
| `refs.share` | `litmus-packages/references-with-lifetimes/inner-block.accept.json`, `litmus-packages/references-with-lifetimes/inner-local.reject.json`, `litmus-packages/references-with-lifetimes/kept-by-a-bound.reject.json`, `litmus-packages/references-with-lifetimes/largest-in-a-loop.accept.json`, `litmus-packages/references-with-lifetimes/shorter.accept.json`, `litmus-packages/references-with-lifetimes/two-borrows-write.reject.json`, `litmus-packages/references-with-lifetimes/two-borrows.accept.json`, `litmus-packages/references-with-lifetimes/with-a-parameter.reject.json` |
| `refs.early` | `litmus-packages/references-with-lifetimes/choice-by-comparing.accept.json`, `litmus-packages/references-with-lifetimes/kept-from-a-branch.accept.json`, `litmus-packages/references-with-lifetimes/largest-in-a-loop.accept.json`, `litmus-packages/references-with-lifetimes/other-branch-writes.reject.json`, `litmus-packages/references-with-lifetimes/two-branches-exclusive.accept.json`, `litmus-packages/references-with-lifetimes/written-in-the-loop.reject.json` |
| `refs.part` | `litmus-packages/references-with-lifetimes/from-self.accept.json`, `litmus-packages/references-with-lifetimes/part-then-whole.reject.json`, `litmus-packages/references-with-lifetimes/shorter-part-then-whole.accept.json` |
| `refs.shorter` | `litmus-packages/references-with-lifetimes/shorter-part-then-whole.accept.json`, `litmus-packages/references-with-lifetimes/shorter-returned.reject.json`, `litmus-packages/references-with-lifetimes/shorter.accept.json`, `litmus-packages/references-with-lifetimes/two-parts-shorter.accept.json`, `litmus-packages/references-with-lifetimes/with-a-parameter.reject.json` |
| `core.check.join.release` | `litmus-packages/references-with-lifetimes/ends-in-a-branch.accept.json`, `litmus-packages/references-with-lifetimes/ends-in-both-branches.accept.json` |

`refs.type` has only accepted examples, because it says what a type means and refuses nothing itself.
**`core.check.join.release`, the one rule that changes what is trusted, has no refused example yet.** No source
program can release a hold on one path only, since the compiler places the releases. Refused
examples in the core's own form would come with the Lean model. The trial has five broken core
programs, one of which only this rule refuses.

All 43 examples are paper examples. `litmus-packages/loop-labels/lifetime.reject.json`, of
[RFC 0097](0097-loop-labels.md), wants `'a` refused as a lifetime. That RFC isn't accepted, and its labels are
told from lifetimes by the `:` after them.

## What has been run

The trial is in
[`spikes/borrow-ends`](https://github.com/nikhilgarg28/proverb/tree/spike/borrow-ends/spikes/borrow-ends),
with today's `Ref` and `let r = x.lend();` in place of new syntax.

- **Ends of borrows.** 39 of 41 programs came out as intended, among them a parser, a
  map lookup and two list walks without `using`. The other two are the misses that `refs.share` and
  `refs.early` are for. Of the 37 that have a Rust version, 35 agree with rustc: it accepts the two
  misses. The trial kept a borrow for every `Drop`, where `refs.use` asks what the `Drop` needs.
- **Existing programs.** Of the 115 litmus programs with `using`, every accepted one is still
  accepted. One refused program gets another error code.
- **The rule for joins.** The core checker's tests pass with it, and five broken programs
  are refused, one of them by the new rule itself.
- **The two misses, by hand.** 27 more programs have the borrows where these rules put them.
  All came out as intended: a group, a borrow before a branch, one before a loop with parts taken from it,
  shorter lifetimes, shared and exclusive, a trait and a `Drop` with `Needs`, a closure given to `filter`, and the refusals. The core also accepts a lifetime that begins before the
  first of two holds taken one after the other. **The compiler doesn't choose any
  of this yet**: neither the groups nor the earlier starts.
- **Speed.** Finding the ends took 0.08 µs for a function without stored references, and 1.5 µs with
  them. Checking 1,800 functions with stored references took 401 ms without it and 402 ms with it.

What costs time is each stored borrow: about 120 µs to check, against 7 µs for a direct `&` argument.
That was measured before the trial, on two generated programs that aren't in it.
`using` has that cost today. A change to how a borrow is written in the core, one step to begin and one to
end in place of five calls, should lower it. It hasn't been built.

Not tried: the syntax, implied `&Alive`, ending a plain `let s = &mut x;` after its last use, and
all of it on `std`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two built-in types replace `Ref` and `RefMut`. An interface shows lifetimes, and what is stored follows from the signature, never from a body |
| Contracts, logic and proofs | Models as today. A proof that mentions a stored reference is a use of it |
| Ownership and permissions | `Alive`, `Dead` and holds stay in the core. `using` stays for locks, memory blocks and other scopes. What closures use is still listed ([RFC 0123](0123-closures-list-what-they-use.md)), except `&Alive`, which their `needs` block has without saying so |
| Erasure and runtime behavior | None. A reference is an address. The earlier start of a borrow may take an address on a path that doesn't use it |
| Modules, compilation and caching | One more walk for each function body. Nothing across functions |
| C interoperability | None |
| Mixed crates | Signatures are the same in both languages. `mixed.references.drop` can stay as it is, or allow such a type with a `Drop` that needs `Alive` |
| Calls | Borrows by arguments start when the call is entered ([RFC 0224](https://github.com/nikhilgarg28/proverb/pull/1186), draft), stored ones too |
| Diagnostics | P0307 shows the borrow, the conflicting use and the later use that keeps the borrow going. If a borrow started early, it names the `if` or loop. P0005, for `'a`, goes |
| Trust model and Lean model | The rule for joins is added to the core checker, and to the Lean model first. No new trusted function. The walk that finds the ends isn't trusted: a mistake in it can refuse a good program, and the core refuses a bad one |

## Calling Rust crates

The owner said on 2026-12-31 that the work on Rust starts with calling Rust crates from Proverb, before
crates mix the two languages. That first step meets references in Rust's signatures, and works with
`Ref` today or with this RFC. What it would need from this one:

- **`&'static T`** is common in Rust. For text and constant tables, `Static<T>` ([RFC 0052](0052-static-data.md)) already is such a reference: it can be
  copied, stored, and read without `&Alive`. But `Static<T>` is only for a `T` that is
  `Literal`, whose value never changes. A `&'static Mutex<u32>`, or any other from `Box::leak`, has no form
  here or today. It needs a real `'static`, or a trusted type of its own. That is **undecided**, and the work on calling
  crates will show how often it comes up. A bound `T: 'static` is Proverb's `T: Closed`
  ([gen.any.closed](../../spec/23-trait-values.md)).
- **Bounds such as `'a: 'b`** have no form here. A Rust function that has one can be called if the two
  lifetimes are made one, which is stricter than Rust and safe. If one of them is the caller's own parameter and the
  other a borrow in the caller, the first has to be shortened with `&'_`.
- **Longer for shorter inside a type.** Rust lets an `Option<&'long T>` be passed for an
  `Option<&'short T>`. Here the reference has to be shortened before it is put in the `Option`. For a
  `Vec<&'long T>` that already exists there is no remedy.
- **Panics.** In that first step a Rust panic is meant to end the program, unlike in RFC 0226's mixed crates. So no
  borrow has to end on that path. If
  unwinding comes, it leaves a borrow's extent as `return` does, and `refs.end` would have to say so.

None of this changes the rules above. `refs.direct` counts bounds because of this step: with a Rust function, nobody
checks the body against the signature that Proverb sees.

## Alternatives

- **Today's design.** `Ref` in the library, with `using`. It needs no change to the core, and what
  a borrow covers can be seen as a block. It costs the nesting and the two systems.
- **Only leave out `using`.** `let r = x.lend();` with ends found by the same walk, and `Ref` still a
  library type. It needs the same rule for joins, and gives most of the convenience. Code would
  still look unlike Rust's, and `&T` and `Ref` would stay apart.
- **All references stored.** One form, as in Rust. Every `&` argument would cost what a `lend`
  does, and proofs would lose what they know about `&mut` parameters.
- **Rust's borrow checker.** It solves constraints between lifetimes, and accepts the programs in the
  table above. Its answer is trusted in Rust. Here it would still have to be turned into holds
  that the core accepts, and the core can't express some of them.
- **A core rule for a hold on some paths only.** It would allow a borrow kept from a branch
  with no earlier start. The core would have to track holds that may or may not be in force, which is
  a larger change to what is trusted than the rule for joins.
- **Borrow on the other paths too.** In place of an earlier start, each other branch could
  make the same borrow at its end. That would allow a write in the other branch. It fails for `xs[i]`, where
  the other branch may have no proof that `i` is in range. It hasn't been tried.

## Prior art

Rust's [non-lexical lifetimes](https://rust-lang.github.io/rfcs/2094-nll.html) end borrows
after their last use and solve constraints at each point of a function. The rules for leaving
out lifetimes follow [Rust's](https://doc.rust-lang.org/reference/lifetime-elision.html), with
`'_` always required in paths, which Rust has as the lint `elided_lifetimes_in_paths`. What a `Drop` needs
tells `refs.use` what Rust's
[drop check](https://doc.rust-lang.org/nomicon/dropck.html) has to assume, or be told with `may_dangle`.

## Unresolved questions

For the owner, in [the issue](../../issues/references-with-lifetimes.md), each with a
recommendation: the model, the rule for joins, implied `&Alive`, the end of names of
places, `&'_ r.*`, and how to write through a reference. They block the build, and don't block a
review of this text.

Left for later, and blocking nothing: `'static`, bounds between lifetimes, what is known
after a stored `&mut`. `'static` matters earlier than the rest, for calling Rust crates.

If this is accepted, the build goes in this order:

1. The rule for joins in the Lean model, with programs that it accepts and refuses. Then
   the same rule in the core checker.
2. A cheaper form of a borrow in the core's text, measured on the trial's programs.
3. The syntax, and the walk that ends borrows.
4. Groups and earlier starts, with the 43 examples here and the trial's programs as tests.
5. `std` moves to the new types, in pull requests of its own. `Ref`, `RefMut`, `lend` and
   `lend_mut` go last. About 300 lines of `std` name them.

After step 4 the trial's comparison runs again: every accepted program must still be accepted, and
checking must not get slower.
