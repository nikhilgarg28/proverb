# RFC 0159: Generic code works at `Heap`

- **Status:** accepted
- **Issue:** issues/type-levels.md
- **Supersedes:** none

## Summary

Code generic over a Corp checks, but can't be used at `Heap`. The same holds for
every other type that keeps typed memory's records: no `List`, no lemma and no
trait of std takes one. This RFC gives definitions *levels*, as Lean's have. A
definition is checked once and works for records and for ordinary types. A
program writes nothing new.

It changes the trusted kernel, by about 250 lines more, and brings it closer to
Lean's, which has the same rule. It changes the part of the decision
[ghost-records-hold-dyn](../decisions/ghost-records-hold-dyn.md) that says that
such types are "never generic arguments" and never in std's containers. That
decision names this step as one that may come later.

The owner accepted it on 2026-12-26. That authorizes the rules of
[chapter 159](../../spec/159-proposed-type-levels.md) and the build that
[type-levels-build](../../issues/type-levels-build.md) plans. It does not take up
containers over any Corp (RFC 0157), which stay paused. Nothing of the build
exists. A trial kernel was written and measured, and the numbers below are its
([spikes/type-levels](../../spikes/type-levels/README.md)).

## Motivation

```proverb-loose
fn make<K: Corp>() -> (t: Token<K>) gives(@(t.n === 3)) { .. }

make<Heap>()                                   // P0907 today
```

```proverb-loose
logic fn swapped<K: Corp>(x: <K as Corp>::Stake, ..) -> @(..) { .. }   // a lemma, checked

swapped<Heap>(..)                              // P0907 today
```

```proverb-loose
trait Clean: Corp { logic fn nothing() -> <Self as Corp>::Stake; }
impl Clean for Heap { .. }                     // P0907 today

logic fn one(r: Rec) -> List<Rec> { .. }       // P0907 today
struct Note { count: u32, seen: Rec }          // P0907 today
```

All of these have one cause. Typed memory keeps a record, `Rec`, of each stored
value, and `Heap`'s stakes are made of records. A `Rec` can hold a value of *any*
ordinary type. If `Rec` were an ordinary type itself, it could hold itself, and a
logic with such a type proves false. So `Rec` is one level above ordinary types.
Generic code is checked for a parameter of the ordinary level, so nothing that
was proved there says anything about `Rec`.

The compiler gets around this today where it had to. It writes a second copy of
four declarations (`Corp`, `State`, `Charter` and `Holding`) one level up, has
its own larger `Option` for memory, and writes out the bodies of some logic fns
in place. `Heap`'s implementation proves for its stakes again what
`foundation::logical` proves for every type. User code has none of these ways
out.

## Design

### What a program sees

Nothing new is written. The programs above are accepted. What a type parameter
takes follows from its declaration:

| Type parameter | Takes |
|---|---|
| Of a struct, enum, union or `prop` | Any type |
| Of a function, logic fn, trait or implementation, with a bound that gives `Logical` (`S: Charter`, `T: Logical + Copy`) | Any type of the logic, records too |
| Of a function, logic fn, trait or implementation, without one (`T`, `T: ?Discard`, `T: Allocator`) | Ordinary types, as today |

Associated types go by their bounds in the same way, so `Stake: Charter` takes
`HeapStake`, and `type Item;` takes ordinary types.

The line is there because of memory. A value of a parameter without `Logical`
can be stored, and a store makes a `Rec` of it, which only an ordinary type fits.
So `struct Note { count: u32, seen: Rec }` can be built, passed, put in an
`Option` and taken apart with `match`, but not pushed into a `Vec`:

```proverb-loose
fn id<T>(x: T) -> T { x }
fn f(n: Note) -> Note { id<Note>(n) }
```

```text
error[P0336]: `Note` holds a typed record, so it can't be used for `T` of `id`
 note: the record is in its field `seen: Rec`
 help: values of `T` may be stored in memory, and memory holds values of ordinary types only
```

`id` stores nothing. It is refused because the rule never looks at a function's
body. Otherwise an edit of `id`'s body could break its callers, and each such edit
would have to check them again.

This limits what a run-time type like `Note` can do. `Option`'s methods and `?`
come from `impl<T: ?Discard> Option<T>`, so an `Option<Note>` has neither. `Drop`,
`Clone` and `PartialEq` don't give `Logical`, so `Note` can't implement them. A
closure that captures a `Note` can't be given to a function, because its bound
(`F: Once`) doesn't give `Logical` either. Ghost code is not limited in this
way: `List<Rec>`, `Option<Rec>` in proofs and all lemmas over logical types work.

The rest of a declaration does count. If a field, a bound or a type in a signature
uses a parameter where only an ordinary type fits, the parameter takes only ordinary
types:

```proverb-loose
trait Need {}                                          // `Self` is ordinary: no `Logical`
logic fn twice<A: Logical + Copy + Need>(a: A) -> A    // so `A` is, too

struct Kept<T> { value: Snap<T>, sized: @(rec_of<T>(value, true).width === ..) }   // `rec_of` makes a `Rec`
```

In std a field does this in one type, `VacantBox`, and bounds do in a few, such as
the allocator in `Box<T, B: Allocator>`.

The type parameters of a trait's own functions take ordinary types too, whatever
their bounds. A generic function gets its trait's logic fns as values, and a value
can't be generic over levels, in Lean neither.

### What stops working

Two kinds of program that are accepted today are refused. In the first, a logic fn
says that it takes any type of the logic, `Rec` included, and then gives it to a
function that takes only ordinary ones:

```proverb-loose
logic fn wrap<T: Logical + Copy>(v: T) -> Rec { rec_of<T>(v, true) }   // P0336 with this RFC
logic fn wrap<T>(v: Snap<T>) -> Rec { rec_of<T>(v, true) }             // accepted, today too
```

Std has one such function, `pack_record`, the one that makes a `Rec`. The build
gives it the second signature.

In the second, a function without the bound gets a record's type and never uses a
value of it, so nothing notices today:

```proverb-loose
fn three<T>() -> u32 { 3 }
fn g() -> u32 { three<Rec>() }                                         // P0336 with this RFC
```

I know of no use for this. A search of the repository's programs for calls with
written type arguments of these kinds found only `pack_record`.

### Levels

The compiler computes a level for every type: 0 for ordinary types, 1 for `Rec`,
and the largest of its parts for a type made of parts. So `List<Rec>` has level 1
and `(Nat, Loc)` level 0. A type parameter that takes any type has a level of its
own, that nobody knows inside the definition:

```proverb-loose
struct Pair<A, B> { first: A, second: B }     // level: the larger of A's and B's

Pair<Nat, Nat>       // level 0
Pair<Rec, Nat>       // level 1
```

Each parameter needs a level of its own. With one for both, `Pair<Rec, Nat>` would
ask for `Nat` at level 1, and the kernel, like Lean's, refuses that: every type
has exactly one level.

A level is always computed from types that are already known. None is guessed or
searched for, and a proof never depends on one. Errors speak of records and
ordinary types, not of levels.

### What the kernel gets

Today a level in the Rust kernel is a number, and only its built-in definitions
can be used at more than one. Now every definition and type may have level
parameters, and a use names the levels to put in:

```proverb-loose
struct Level { least: u32, parts: Vec<(Param, u32)> }   // the largest of `least` and each `param + n`
```

There are three trusted pieces:

1. **Levels.** Plus one, the larger of two, putting levels in for parameters, and
   comparing. A parameter never stands for `Prop`, the type of propositions, so every
   level has one shortest form, and two levels are equal exactly when these are the
   same.
2. **Uses.** A constant is used with as many levels as its declaration has
   parameters. Its type and body are the declaration's with the levels put in.
3. **Inductive types.** A field's level is at most the type's for every choice of
   levels. The rules for recursors and projections are the same as today.

Today's special cases go: that an inductive type is of one of two levels, that a
type of the higher one may not contain itself, and a second copy of the axiom
that two functions with equal results are equal.

In the trial, levels were 136 lines, and uses and inductive types came to about 230
new lines in place of 65 old ones. Some of the new ones only measure.

### Why it is sound

The rules are a part of Lean's. The Lean model hands each declaration and proof to
Lean's own kernel, now with level parameters. As today, `diff-proof` gives both
kernels the same terms, and Lean checks every proof of std again. The trial did
the second for all of std, with levels put in by the rule above: Lean's kernel
accepted all 338 types, all 3,940 definitions and each of the 11,143 proofs that it
finished. It ran out of time on 61, as it does without levels.

Trusted functions are different. Nobody checks a body for them, so a mark that
says "any type" is itself trusted. `Share` in `foundation::perm` has six, and their
parameter is bounded by `Charter`, so they come to hold for the Heap's stakes too.
The Lean proofs behind them (`trusted.deeds`, `lean/Proverb/Ledger.lean`) are written
for one level. They don't depend on that: the file passes Lean unchanged but for the
lines that name the stakes' type. Step 1 of the build makes that change, before any
mark exists. The trusted functions of `foundation::corp`
already have a second copy for the Heap.

### What the core checks

Each type parameter and associated type carries a mark that says whether it takes
types of any level. Elaboration writes the mark, and Core checks, wherever a type is
put in, that an unmarked parameter gets an ordinary one. Where a body is checked, a
wrong mark can only make that check fail.

One such check is missing today. Core accepts this:

```proverb-loose
fn ignore<S: Logical + Copy>(a: S) -> u32 { 42 }
fn f(a: Rec) -> u32 { ignore<Rec>(a) }
```

`ignore` was checked for ordinary types only. I found no way to prove something
false with it, because the logic refuses `Rec` in the contract of such a call.
The new check closes the gap, and this program becomes one that is meant to be
accepted.

### What it costs

The trial ran std's 3,940 definitions, 338 types and 11,143 proofs, taken from the
term file that main writes, through three kernels. It put levels in where the rule
above says, and 754 definitions then took types of any level. No proof had to change.
Twelve definitions, which the next section names, stayed ordinary.

| Kernel, one core | Instructions | Time |
|---|---|---|
| Main with PRs 836 and 839 to 843 | 7.81 billion | 2.73 s |
| Trial, nothing uses levels | 8.11 billion (+4%) | 2.69 s |
| Trial, levels by the rule | 8.34 billion (+7%) | 2.72 s |

The times are medians, and runs differ by about 3%, so they show no difference. The
instructions are exact, and part of them can be saved: two small changes brought
the second row down from 8.66. Std is checked when the compiler is built, so the last
row is not a cost of a user's build. A user's program pays for the levels of what it
uses. That is bounded by the same few percent of the kernel's part of a check, and
no user's program has been measured.

| | Today | With levels |
|---|---|---|
| Terms of std | 857,651 | 869,246 (+1.4%) |
| Different lists of levels | 9 | 205 |

PR 841 keeps a constant's list of levels inside the constant's id if its number is
below 256, so all of std's fit.

An edit of a body changes no mark and no level parameter, so incremental checking
rechecks what it does today.

### What the build must change besides the kernel

- Elaboration writes levels as numbers in about 180 places. Each one becomes the
  level of a type that is known there. This is the largest part of the work.
- The derived `DecidableEq` of `List`, `Option` and `Result` computes a *type* with a
  `match`: for `Some(x)` one made of `T`'s values, for `None` one without. The first
  has `T`'s level and the second level 0, and the arms of a `match` need one type.
  Elaboration has to wrap the smaller one. These are eleven of the twelve
  definitions that the trial could not raise as they are. The twelfth is
  `pack_record`.
- The second copies, the larger `Option` and the written-out bodies are deleted.

## Rules

| Rule | Examples |
|---|---|
| `logic.level` | `litmus-packages/type-levels/containers-of-records.accept.json`, `litmus-packages/type-levels/record-in-a-struct.accept.json`, `litmus-packages/type-levels/function-at-heap.accept.json`, `litmus-packages/type-levels/record-of-any-logical-type.reject.json` |
| `logic.level.param` | `litmus-packages/type-levels/function-at-heap.accept.json`, `litmus-packages/type-levels/lemma-at-heap.accept.json`, `litmus-packages/type-levels/subtrait-of-corp.accept.json`, `litmus-packages/type-levels/trait-at-record.accept.json`, `litmus-packages/type-levels/containers-of-records.accept.json`, `litmus-packages/type-levels/record-in-a-struct.accept.json`, `litmus-packages/type-levels/two-levels.accept.json`, `litmus-packages/type-levels/ghost-argument.accept.json`, `litmus-packages/type-levels/record-of-a-type.accept.json`, `litmus-packages/type-levels/field-needs-ordinary.accept.json`, `litmus-packages/type-levels/field-needs-ordinary.reject.json`, `litmus-packages/type-levels/bound-needs-ordinary.accept.json`, `litmus-packages/type-levels/bound-needs-ordinary.reject.json`, `litmus-packages/type-levels/proposition-of-records.accept.json`, `litmus-packages/type-levels/member-parameter.accept.json`, `litmus-packages/type-levels/member-parameter-at-record.reject.json`, `litmus-packages/type-levels/associated-type-of-records.reject.json` |
| `logic.level.arg` | `litmus-packages/type-levels/record-of-a-type.accept.json`, `litmus-packages/type-levels/record-at-a-run-time-parameter.reject.json`, `litmus-packages/type-levels/unused-parameter.reject.json`, `litmus-packages/type-levels/bound-needs-ordinary.reject.json`, `litmus-packages/type-levels/record-of-any-logical-type.reject.json`, `litmus-packages/type-levels/field-needs-ordinary.reject.json`, `litmus-packages/type-levels/member-parameter-at-record.reject.json`, `litmus-packages/type-levels/associated-type-of-records.reject.json` |
| `core.level` | `litmus-packages/type-levels/function-at-heap.accept.json`, `litmus-packages/type-levels/subtrait-of-corp.accept.json`, `litmus-packages/type-levels/trait-at-record.accept.json`, `litmus-packages/type-levels/member-parameter.accept.json`, `litmus-packages/type-levels/member-parameter-at-record.reject.json` |
| `core.level.check` | `litmus-packages/type-levels/subtrait-of-corp.accept.json`, `litmus-packages/type-levels/ghost-argument.accept.json`, `litmus-packages/type-levels/record-at-a-run-time-parameter.reject.json`, `litmus-packages/type-levels/associated-type-of-records.reject.json` |
| `core.kernel.level` | `litmus-packages/type-levels/function-at-heap.accept.json`, `litmus-packages/type-levels/lemma-at-heap.accept.json`, `litmus-packages/type-levels/containers-of-records.accept.json`, `litmus-packages/type-levels/two-levels.accept.json` |

No example can show the kernel refusing a wrong level, because a program can't
write one. `diff-proof` and the kernel's tests do that. The examples have not been
run as this RFC decides them. On main of 2026-12-26, eight of the thirteen accepted
ones are P0907. `member-parameter` is P0300, because the compiler does not support
such a trait yet, and the other four are accepted. Of the seven rejected ones,
`record-of-any-logical-type` and `unused-parameter` are accepted, and the others are
P0907 or P0300.

The rules change these accepted ones, as the chapter's last section says:
`core.decl.inductive`, `types.logical.recursive`, `core.syntax.terms`,
`core.any.kernel` and `core.decl.inductive.group`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Types that hold records may be used for the type parameters of the table above. Type checking and the choice of implementations do not change. P0336 comes from elaboration, after them |
| Contracts, logic and proofs | Lemmas over any logical type hold for records. Search finds what it finds today; no level is searched for. Types that contain each other (RFC 0127) have one level together, as in Lean |
| Ownership and permissions | None. The claims of `Heap` and of other Corps come to share one declaration |
| Erasure and runtime behavior | None. Levels and marks erase |
| Modules, compilation and caching | Marks and level parameters are part of a signature, and never depend on a body. A type's depend on its fields, private ones included, as its size does. Stored terms keep their layout: a level that is not a number is a list in the store. Stored libraries are rebuilt once |
| C interoperability | None |
| Trait values (RFCs 0012, 0053) | None. In proofs a trait value is opaque, so its level is 0 whatever is in it. A type that it hides is ordinary |
| Diagnostics | P0336. It replaces the P0907s above. No message says "universe" or "level" |
| Trust model and Lean model | `trusted.kernel` covers about 250 lines more. `trusted.deeds` comes to cover the Heap's stakes, and its Lean proofs are stated for every level. The Lean model passes level parameters to Lean's kernel, and models the marks and their check |

## Alternatives

- **Check a second copy of each generic function used with records.** The kernel does
  not change. The compiler makes the copy when a program uses the function at
  `Heap`, so it needs the function's body, and an edit of a body then rechecks the
  callers' copies. Today code is checked against signatures only
  (`gen.compile`). Checking a body twice costs what the body costs. For `Vec` and `Box`
  that was 0.18 s of the 2.7 s above, or 7%, for std alone, and each container
  that a user writes over any Corp pays its whole check again.
- **Make every Corp's stakes one level up.** There is one copy, and Corps with
  ordinary stakes have to wrap them. `List<Rec>`, `Option<Rec>` and every lemma
  about stakes still need a larger copy by hand, as now.
- **One flag for "all parameters large".** Simpler than a level for each parameter.
  It refuses `Pair<Rec, Nat>` and the stakes of two different Corps in one call.
- **Accept a type of level 0 where one of level 1 is asked for,** as Rocq does. Then
  one level for a whole definition would do in most places. Lean's kernel does not
  accept that, so Lean could no longer check std's proofs as they are.
- **Find out from a function's body whether it stores a `T`.** More programs are
  accepted, among them `id<Note>`. An edit of a body can then break its callers.
- **Let programs write what a parameter takes,** such as `T: Any`. That can be
  added later for functions like `id` and `Option`'s methods, without changing a
  program that is accepted under this RFC. Nobody has asked for it yet.
- **Keep the copies.** No trusted code changes. No generic code works at `Heap`, and
  RFC 0157 stays impossible.

## Prior art

- [Lean](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes):
  definitions take level parameters, are checked once, and a type is in one level
  only. We take this rule. In Lean the writer can name levels; here none can.
- [F*](https://fstar-lang.org/tutorial/book/part2/part2_universes.html): the closest
  in use, a language for programs whose levels are mostly inferred. A type is in one
  level only there too. F* finds levels by solving constraints, where we compute them
  from the declarations.
- [Rocq](https://rocq-prover.org/doc/v9.2/refman/addendum/universe-polymorphism.html):
  a type of a lower level also counts as one of a higher level, and types such as
  lists can be declared to work at several levels without being polymorphic.
- [Agda](https://agda.readthedocs.io/en/latest/language/universe-levels.html): levels
  are values that a program computes with.

## Unresolved questions

None. The owner accepted the RFC on 2026-12-26 with the recommended answers in
[type-levels](../../issues/type-levels.md): levels are in the trusted kernel, and a type
parameter takes records by the bound `Logical`. That leaves run-time types such as
`Note` without `Option`'s methods.

The build is planned in [type-levels-build](../../issues/type-levels-build.md), in
seven steps with a measured exit for each. It starts after PRs 836 and 840 to
843, which change the same kernel files.
