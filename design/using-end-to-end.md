# `using`, from source to a running program

- **Status:** proposed

How a program that contains `using` gets through every stage of the
compiler. The statement's meaning is settled ([scopes](scopes.md),
`ops.using`), and so are the core's rules for it
([core contents](core-contents.md), `core.check.hold`, `core.check.enter`,
`core.check.enter.token`). This record decides what the stages between
the two do, what `std::lifetime` must declare, and in what
order the work is done.

## The problem

```
import std::lifetime::{Alive, Lifetime, Ref};

struct Counter { hits: u32, limit: u32 }

fn over<k: Lifetime>(c: Ref<k, Counter>) -> bool
    needs(&Alive(k))
{ c.hits > c.limit }

fn check(c: &Counter) -> u32 {
    using r = c.lend();
    if over(r) { return 1; }            // exit runs before the return
    0
}

fn bump() -> u32 {
    let mut n = 5u32;
    { using r = n.lend_mut(); *r += 1; }
    assert(n == 6);
    n
}
```

Today this program parses, resolves, and type checks with `r` of unknown
type. Elaboration reports P0300 for both functions and leaves them out of
the core program. Nothing after elaboration ever sees a `using` that came
from source.

Where each stage stands:

| Stage | State | What is missing |
|---|---|---|
| Parse | Done: `UsingStmt`, `UsingExpr` | Nothing |
| Resolve | Done: the pattern is bound for the block; the Lean reference agrees | Nothing |
| `std::lifetime` | A comment. `Lifetime`, `Ref`, `RefMut`, `Lent`, `Scope`, `Alive`, `Dead` are found by name with no declaration (`PLANNED`) | Every declaration; `Lend`, `LendMut`, `Lending`, `LendingMut` are not even on the list. Blocked on how a trusted declaration is written ([std-trusted-declarations](../issues/std-trusted-declarations.md)) |
| Type check | The scope expression is checked; the pattern gets an unknown type. Permission and proposition families and interfaces are unknown types. No associated types | The type of the name bound; `Alive(k)` and `k: Lifetime` as things with types; `*r` and `r.f` through `Deref`; the key's scope |
| Elaborate | P0300. Also P0300 for everything `using` rests on: aliases, accessors, generic functions, permissions in contracts, calls of `std` other than `assert` | Holds, `enter`, the exits and releases on every way out, logical parameters and results, permission arguments, the lifetime library's declarations in the core program |
| Core, Lean model | Done: `hold`, `hold` of an accessor call, `release`, `enter`, the pinned token, with litmus and random programs. The lifetime library is a set of trusted declarations made per type by a helper (`lifetimeDecls`), named `lend.T`, `Lending.enter.T`, `Ref.deref.T` and so on, and the interpreter runs them by those names | Both `exit`s are trusted, though the library gives them a body; `RefMut.deref` consumes the reference; a declaration with no body is accepted whatever its contract; the type names can be a program's; the tests lend only `u32` and one linear struct; three rules have no program rejected by them alone |
| Core, compiler | The checker the compiler uses covers no hold and no scope. A program with a scope is sent to the reference checker, which covers them, and accepts any declaration with no body | A check of trusted declarations; and the fast checker must cover holds and scopes before the reference checker is removed ([two core checkers](../issues/two-core-checkers-in-the-compiler.md)) |
| Erase, C, Cranelift | Done for core programs in the model's naming: a hold is an alias, `enter` takes the address of the held place, `exit` is nothing, `deref` is a load through the pointer | Behaviour and layout chosen by data, not by spelling; it has only been run on core files, never on output of elaboration |
| Litmus from source | Eleven programs under `ops-using/` and `life-lend/`, all "left out" in elaboration's record. All but one use `Set`, `Vec`, closures or iterators | Programs the first slice can run |

There is a second gap under the first. The core of chapter 13 has type
parameters, interfaces and implementations (`core.syntax.decls`,
`core.check.interface`). The core that the model and the compiler
implement has none of them: every type is closed, and a scope is a pair of
function names in the program's `scopes` list. `std::lifetime` is generic
in the type lent. Something has to stand between the two.

## What other languages do

Languages with a scoped-resource statement compile it to a call on entry
and a call in a cleanup handler on every exit, and trust the programmer
not to keep what the scope handed out; a use after the block is a runtime
error or undefined. Languages with borrow checking have no such statement
for lending: a borrow's extent is inferred from uses, the checker knows
lifetimes natively, and the library types that tie a borrow to a region of
code do it with a closure, with the loss of `return` and `?` that
[scopes](scopes.md) describes. Verified languages that put lifetimes in a
library over a separation logic do it in a proof assistant, with no
surface statement and no compiled program.

None has this design's split, where the statement is general, the core
checks a hold and a pinned token without knowing what a lifetime is, and
lending is trusted declarations in the library. So there is no
implementation shape to borrow. What can be borrowed is the lowering of
cleanup: one stack of things to undo, walked from the top down to the
target at every exit, which is what elaboration already does for `end`.

## The design

### One stack of things to undo

Elaboration keeps a stack of scopes, each with the locals declared in it,
and at a `return`, `break` or `continue` emits `end` for the locals of
every scope left. A `using` pushes an entry onto the same stack, between
the locals around it: the hold's name, the token's name, and the `exit`
function. Leaving the block, by its end or by a jump, walks the stack
downward and emits, per entry, either `end x` or
`exit(&e; token); release e`. That is `elab.hold` and `ops.using.order`
with no second mechanism.

`check` above becomes the following, with `L::` standing for the internal
names of the next section:

```
fn check(c: & Counter) -> u32 {
    hold e = L::lend<Counter>(&c);
    enter r := L::Lending<Counter>::enter(&e) -> (k, a);
    var t: bool;  t := over(copy r; &a) [k];
    case t {
        true  => { L::Lending<Counter>::exit(&e; a) [k]; release e; return 1 }
        false => { }
    }
    L::Lending<Counter>::exit(&e; a) [k]; release e;
    return 0
}
```

`using r = n.lend_mut()` is a hold of the accessor's `&mut` result and a
shared hold of that, entered, as the model's litmus programs write it.

A value that leaves the block is computed before anything is undone.
`return *r` and the last expression of the block form are evaluated into a
temporary declared before the scope's entry, while the token is still
held; then the exits and releases run; then the jump or the block's value
uses the temporary. A `break` or `continue` of an inner loop walks only
the entries pushed since that loop began, so a scope around the loop stays
entered.

The block form is the statement form in a block of its own
(`ops.using.block`). `using (k, r) = e;` names the key, which is otherwise
an invented name. `using (a, b) = (e1, e2);` is two entries
(`ops.using.pattern`).

### The lifetime library in the core program

`std::lifetime` declares the types and functions of `life.types` and
`life.lend` once, generically. The implemented core has no type
parameters. Three ways to connect them:

- **A. A bounded bridge: elaboration writes one instance of each lifetime
  declaration per type lent.** Nothing changes in the checkers' statement
  rules. Cost: this is specialization before checking, which
  [the compiler plan](compiler.md) rules out, so it has to be shown
  harmless case by case, below; it does nothing for a generic function of
  a program; and the instances must be told apart from a program's own
  declarations and checked against what the library is approved to say.
- **B. Implement `core.syntax.decls` and `core.check.interface` first**:
  type parameters, interfaces and implementations in the model, both
  checkers, the format and erasure. Then `std::lifetime` goes into the
  core as written. This is the core the specification describes and all
  generic code needs it. Cost: it is the largest piece of core work
  outstanding, it has open questions of its own
  ([core-impl-member-signature](../issues/core-impl-member-signature.md)),
  and `using` waits behind all of it.
- **C. Keep the lifetime types built into the compiler's core** (`Ref`,
  `Deref`, `Lend`, which the format still carries). Rejected: the accepted
  core has none of them, and they are to be removed.

A is recommended, as a stage on the way to B, under the conditions that
follow. A function of a program with a type parameter stays P0300 until
B. A function generic only in a lifetime, such as `over` above, needs no
type parameter: `k` is a logical parameter, which the implemented core
has.

**What is instantiated.** Two kinds of declaration, and nothing else:

| Kind | Declarations | In the core |
|---|---|---|
| Trusted, no body | `lend`, `lend_mut`, the two `enter`s, the accessors of `Ref` and `RefMut`; the types `Lending`, `LendingMut`, `Ref`, `RefMut` | One declaration per type lent, checked for admission (below) |
| Checked, with a body | The two `exit`s | One function per type lent, with its body, checked as any function is |

`exit` is not trusted. Its body is `end(alive)`, and it is generic in the
type lent, so "no body to check twice" does not cover it. Each instance is
emitted with its body:

```
fn L::Lending<Counter>::exit(self: & L::Lending<Counter>; alive: Alive(k)) [k] {
    L::end(alive) [k];
    return ()
}
```

`end` is the rule *End*: it consumes `Alive(k)` and gives `@Dead(k)`. It
does not mention the type lent, so it is one trusted declaration. A
wrapper that did not consume the token would be rejected by the core, as
any function that leaks a permission is. Checking the same short body
once per type lent is the whole cost of instantiating before checking,
and it is the only body treated this way. The model's `lifetimeDecls`
makes both exits trusted declarations today; that changes in the model
first.

**Identity.** An instance is keyed by the declaration and the full
resolved type it is instantiated at, not by a spelling. Its core name is
the declaration's path in `std` followed by the core type in angle
brackets: `std::lifetime::Ref<u32>`, `std::lifetime::Lending<a::Pair>::enter`.
No source declaration has a core name that contains `<`, so a program's
`struct Ref_u32` or `fn lend_u32` cannot be one. The model's type names
(`Ref_u32`, `Lending_u32`) are legal source identifiers, and are replaced.

### What runs, and what is admitted

A trusted declaration has no body, so something must say what it does at
run time, and something must check that an instance elaboration wrote is
the declaration the trust model approved. Elaboration is not trusted
([trust model](TRUST.md)). Today the eraser and the model's interpreter
choose the runtime behaviour by the function's name, and the core checker
accepts any function with no body without looking at its contract. An
instance of `Ref::deref` written without `needs(&Alive(k))` would be
accepted and given the pointer load, and nothing in the core would miss
the precondition.

Two ways to say what runs:

- **A. Keep the names.** Cost: representation and behaviour depend on
  spelling, and the model's convention becomes an interface of the source
  compiler.
- **B. Data in the format.** A function with no body may carry
  `trusted: { rule, types }`, and a type `builtin: { name, types }`: an
  entry of a fixed table and the types it is instantiated at. The
  interpreter, the eraser and the checker read the entry; none reads the
  name. Cost: a schema change, made in the model first, and the eraser's
  tests of names rewritten.

B is recommended, now: this is the point where the convention would
otherwise become an interface.

A tag selects behaviour; it checks nothing. And checking the tagged
declarations is not enough either. A function with no body, no tag and no
runtime parameters, with the contract `needs(&Alive(k)) gives(Alive(k))`,
borrows a scope's pinned token, which `core.check.enter.token` allows, and
hands back a second one. The program passes the first to `exit`, releases
the hold, and reads through a reference with the second. Every lifetime
declaration in it is the approved one, and erasure never asks what the
helper does, because nothing of it runs. Any assumption a program can
state freely undoes the lifetime rules.

So the core checker gains an admission check on every function with no
body, at the boundary of declarations; its statement rules still know
nothing of lifetimes. A function with no body is exactly one of two
things, and is otherwise rejected:

1. **A table entry.** It carries a tag, the tag names an entry of the
   checker's table, and the declaration equals that entry instantiated at
   the types given: the parameters with their modes and types, the
   logical parameters and results, the `needs` and `gives`, the result's
   type and mode. A tagged type likewise: `Copy`, plain or linear, and its
   layout. A missing tag, an unknown tag and a declaration that differs
   are all rejected, before any body is checked.
2. **An import.** It has C linkage, and is believed under
   `assumed.c-contracts` as now. Its signature and contract mention no
   type and no permission or proposition family that the table defines,
   so an import cannot give, take or duplicate an `Alive`.

Only an admitted table entry gets a runtime behaviour from the table.
`scopes` may name as an `enter` only an admitted `enter`, paired with the
`exit` instance for the same type.

What the table holds in this slice:

- the lifetime declarations the slice uses, from `life.types`,
  `life.rules` and `life.lend`;
- the memory primitives the model already declares for its one-cell
  blocks (`alloc`, `init`, `read`, `take`, `free`), with the contracts
  they have today. Nothing about them changes but the tag. They keep
  their present runtime treatment; a general table for memory, ranges,
  fractions and the token rules comes when those declarations move to
  `std`.

The model's litmus and random programs declare a few other functions with
no body as test assumptions (`mint`, `redeem`, `consume`, `spend` and the
like). Each is given a body, or the program is rewritten without it; one
that cannot be is a question for the owner, not a third class.

The table is written in the Lean model and again in the compiler's core
crate. `diff-core` compares verdicts on: declarations mutated one field at
a time (a mode, an index, a dropped `needs`, a `Copy` flag); a tag
removed; an unknown tag; the token-duplicating helper above; an import
that gives an `Alive`.

| Entry | At run time |
|---|---|
| `lend`, `lend_mut` | The place given |
| `Lending::enter`, `LendingMut::enter` | The address of the held place |
| `Ref::deref`, `RefMut::deref`, `RefMut::deref_mut` | The place the pointer addresses |
| `end` | Nothing |
| `Lending<T>`, `LendingMut<T>` | The layout of `T` |
| `Ref<k, T>`, `RefMut<k, T>` | One pointer |

This is a rule of the core, proposed below as `core.check.trusted`. The
trust does not move to elaboration: what is trusted is the eleven rules,
as now, and that the checker's table states them, which is part of
`trusted.core-checker` and `trusted.model`. The gap this closes is
recorded as
[a soundness issue](../issues/trusted-declaration-not-checked-against-its-rule.md).

### Access through a `RefMut`

Chapter 10 gives `Ref::deref(self)` and no signature for a `RefMut`. The
model's `RefMut.deref` takes the reference by value. A `RefMut` is
move-only, so `*r += 1` would consume `r`, and a second `*r += 1` would be
a use after a move. Two ways:

- **A. Borrow the reference.** `fn deref(&self) -> &T` and
  `fn deref_mut(&mut self) -> &mut T`, each with `needs(&Alive(k))`. `*r`
  assigned to, or passed by `&mut`, is `deref_mut`; elsewhere `deref`.
  `*r += 1` is one hold: `hold w = deref_mut(&mut r; &a)`, the new value
  computed and assigned through `w`, `release w`. `r` is held for that
  statement and usable after it. This is the rule *Open* with the
  reference kept.
- **B. Consume it**, as the model does, and give back a new `RefMut` at
  the release. Cost: elaboration would rebind the program's `r` at every
  use, and the final value of the old one would have to be related to the
  new.

A is recommended. The model's declaration changes in the model first.

A borrows `r` by `&mut`, and a local is borrowed by `&mut` only if it is
declared `mut` (`values.local`). `using r = n.lend_mut();` binds `r`
without `mut`, in the decided example
`life-lend/using-lend-mut.accept` among others, and then writes `*r += 1`.
Elaboration cannot simply skip the check: the source rule has to say which
is right.

- **A1. The binding is declared `mut`.** A name bound by `using` follows
  `values.local`: `using mut r = n.lend_mut();` to write through `r`,
  plain `using r` to pass it on by value or read through it. The pattern
  already parses. It is the rule every other local follows, and it is not
  only a formality: a write through `r` changes what `r` stands for in a
  proof, since `&mut r` gives `r` a new snapshot. Cost: `mut` on a name
  whose pointer never changes, at every exclusive scope that is written
  through directly; and the decided example changes to `using mut r`,
  with its plain form becoming a rejected example.
- **A2. `deref_mut` may borrow a binding that is not `mut`.** A source
  rule that `*r` written through, for a type that implements `DerefMut`,
  borrows `r` by `&mut` whatever its declaration. Cost: it holds for every
  such type, so a write through an owning pointer bound without `mut`
  would be accepted too; narrowing it to `RefMut` makes the language know
  a type of the library, which it does not.

A1 is recommended. Passing `r` by value, as `bump(r)` in `life.lend` and
`r.iter_mut()` in `ops.for.lend` do, needs no `mut`, so those rules'
programs stand as written.

### Type checking

The type checker has no associated types, and `Scope` is three of them.
What `using` needs from it is small: the type of the name bound, and the
key.

- **A. Read the implementation.** For `using p = e`, find the one
  implementation of `Scope` for the type of `e`, and take the result of
  its own `enter`, which is written out in full:
  `fn enter(&self) -> (k: Lifetime, r: Ref<k, T>) gives(Alive(k))`. The
  name is bound to the runtime result with the implementation's type
  arguments put in; the key is a fresh rigid name scoped to the block; the
  token is a permission of the declared type, in scope for the block. The
  associated types are parsed and recorded, and an implementation whose
  `enter` and `exit` do not agree with them is an error, but nothing is
  ever computed through `Inside<k>`. A type that has no implementation of
  `Scope` is an error at the `using`. The implementation is checked as
  one thing: `Key`, `Inside` and `Token` against the logical result, the
  runtime result and the `gives` of `enter`, and against the `needs` of
  `exit`, with the two functions agreeing on the key's type and the
  receiver. A projection written in a program, `S::Inside<k>` or a use of
  `Key` outside the implementation, is rejected with its own message,
  not given an unknown type.
- **B. Associated types in general**, with `Scope` as their first user.
  Cost: projection and normalization in the type checker and its Lean
  reference, for one interface.

A is recommended. For a scope expression of a concrete type, which is all
the slice has, it gives the types B would, so B can replace it without
changing what the slice accepts. It has no answer for a parameter
`S: Scope`, where there is no implementation to read; that needs B and is
P0300 until then.

The rest is not particular to `using` but nothing with a `Ref` in it type
checks without it: a permission family applied to an index (`Alive(k)`) is
a type of permissions; `k: Lifetime` is a logical parameter and may appear
in types; `*r`, `r.f` and `r.m()` go through `Deref` and `DerefMut`
(`ops.deref`, `ops.deref.dot`); a local declared outside the block whose
type mentions the block's key is rejected (`ops.using.key`).

### `std::lifetime`

The module declares, as chapter 10 gives them: `Lifetime`, `Alive`,
`Dead`, `Ref`, `RefMut`, `Lent`, `Scope`, `Lend`, `LendMut`, `Lending`,
`LendingMut`; the two implementations of `Scope`; `deref` on `Ref`;
`deref` and `deref_mut` on `RefMut`; `end`. Of the eleven rules, the first
slice needs *Lend held*, *Read*, *Open* and *End*. The other seven are
declared with their contracts and have no entry in the checker's table
until a slice needs one, so no core program can use them yet.

A trusted one cannot be written until
[std-trusted-declarations](../issues/std-trusted-declarations.md) is
decided. This record recommends its option A,
`trusted "reason" fn f(..) ..;`, allowed only in `std` and only for a
declaration the trust model lists; the reasons are printed in a build's
trust report beside the C ones. It cannot be confused with a body still to
be written.

No trusted rule is added. `core.check.trusted` narrows what the trusted
rules leave to belief.

### Errors

A core rejection is the compiler's bug, so each way a `using` can be wrong
needs a check before the core, with its own code and page.

| Mistake | Rule | Checked in |
|---|---|---|
| The scope expression's type does not implement `Scope` | `ops.using` | Type check |
| `enter` or `exit` called by name | `ops.using.only` | Type check |
| The key leaves the block in a type | `ops.using.key` | Type check |
| The token moved, consumed, stored or passed by value | `ops.using.token` | Elaboration: the token is a known name, and the only by-value use it may have is the exit elaboration writes |
| A use of the held place that its hold forbids | `ops.using` step 3 | Elaboration, by the table below |

| Hold | Through the original place, allowed | Rejected |
|---|---|---|
| Shared (`lend`) | A read, a copy, `&` | Assignment, a move, `&mut` |
| Exclusive (`lend_mut`) | Nothing | Every use, a copy of a `Copy` value and `&` included |

A use conflicts with a hold when its place overlaps the held place: the
same place, a part of it, or a place it is part of. With `p.f` held, `p`
and `p.f` conflict and a sibling `p.g` does not. The core keeps its own
check of all of this (`core.check.hold`) and stays the authority; the
front end's check exists for the message.

The hold check is the first ownership check in the front end. Elaboration
does not check moves yet; a use after a move is found by the core and
reported as P0301 with the core's message. The choice for holds:

- **A. Check them in elaboration now**, by mode and overlap as above.
  The stack entry already records which place is held and how. The
  programmer gets "`set` is held shared for the block" with the `using`
  pointed at.
- **B. Leave them to the core and P0301**, as moves are, until the front
  end checks ownership as a whole.

A is recommended: the decided example `using-place-held` gives the
message, and a first use of a feature that ends in "this is a compiler
bug" is a poor one.

### The first slice

From source to a running program, the slice covers:

- `using r = p.lend();` and `using r = p.lend_mut();` where `p` is a
  local, a parameter or a field of one, of a type elaboration already
  covers: an integer, `bool`, or a struct or enum of the program;
- the statement form, the block form with its value, and the key named by
  `using (k, r) = ..`;
- several independent scopes in one statement,
  `using (a, b) = (x.lend(), y.lend());`, each with its own key
  (`ops.using.pattern`), told from the key form by the tuple on the right;
- a scope inside a scope;
- `return`, `break` and `continue` out of the block, and a `using` in a
  loop body;
- `*r` read and written, and `r.f` read;
- `r` passed to a function with `<k: Lifetime>` and `needs(&Alive(k))`,
  the permission argument found by elaboration.

Not in it, each reported as P0300 where written: `?` out of a scope
(`Option` and `Result` are not elaborated); several places lent under one
key, `(&xs, &ys).lend()`, and `split` (`life.lend.several`);
`for x in &p` (`ops.for.lend`); `Ref::get`, whose contract speaks of what
the reference refers to and has no counterpart in the model yet; a closure
that captures a `Ref`; a `Ref` stored in a struct or a collection; an
implementation of `Scope` in a program; a parameter `S: Scope`; a function
with a type parameter. Aliases, `let x = &p;`, use the same stack entry
without the `enter` and are the natural next step, but are not needed here
and are left out.

The source examples, small accepted and rejected programs on either side
of each line:

| Question | Accepted | Rejected |
|---|---|---|
| Nested scopes | An inner scope on a second place, exited first | The inner reference assigned to a local of the outer block |
| A value leaving by an early exit | `return *r`; the block form's value `{ *r }` | – (the order is observed by the `run` line) |
| A loop inside a scope | `break` and `continue` of the inner loop, the reference used after it | – |
| A scope inside a loop | One scope per iteration, with a `break` out of it | A reference kept across iterations |
| The key | Named, and used in a helper's type | A local outside the block given a type with the key |
| The token | Borrowed by a helper | Passed by value; ended by hand |
| Shared hold | The place read and passed by `&` in the block | Assigned; moved; passed by `&mut` |
| Exclusive hold | – | A `Copy` place read; the place passed by `&` |
| A field held | The sibling field written | The field written; the whole struct moved |
| Writing through | `using mut r`, `*r += 1` twice, the place read after the block; plain `using r` passed by value to a function that writes | `*r += 1` with plain `using r` |
| Names | A program that declares `struct Ref_u32` and `struct Lending_u32` and lends a `u32` | – |

### Order of work

Each line is one build pull request, stacked in this order, with its own
tests; the model comes first, as for every feature. The lines are an
outline of what depends on what, not a reason to wait for the last one
before a program runs from source.

| | Work | Depends on |
|---|---|---|
| 1 | Model: the format's tags, the table of approved declarations and the admission check on every function with no body, with the test assumptions given bodies; `exit` as a checked instance over a trusted `end`; `RefMut`'s accessors by borrow; the new names; lending a struct with fields and a field place; random programs with `lend_mut`, a `using` in a loop and mutated declarations; litmus programs for the three rules no program rejects alone (an outer hold released while an inner one keeps it, a scope exited by another implementation's `exit`, a `case` on a `bool` with an arm missing) | – |
| 2 | Compiler core: the same format, table and admission check in the checker; the eraser reading tags; both backends; `diff-core` on the mutated declarations | 1 |
| 3 | `std::lifetime` written; its names leave `PLANNED` | The trusted-declaration decision |
| 4 | Type check: permission types, lifetime parameters, `using`, `Deref`, the key's scope; the Lean reference for types kept in step | 3 |
| 5 | Elaboration: logical parameters and results, permission parameters and arguments, accessor calls as holds, the stack entry for a scope, the instances per type lent, the checks of the token and of held places. With it, tests from source: each accepted example of the slice elaborates to core the checker accepts, and runs | 2, 4 |
| 6 | The full table of source examples above under `litmus/ops-using/` and `litmus/life-lend/`, with `run` lines, built by both backends and compared with the model's interpreter | 5 |

**A gate on merging.** A core program with a scope is checked by the
reference checker today; the checker the compiler uses covers no hold and
no scope. From step 2 on, no pull request of this plan merges, and the
reference checker is not removed, unless a checker in the compiler that
covers `hold`, `release`, `enter`, the pinned token and the admission
check is on `main`. Either the reference checker stays until the fast one
covers them, or covering them in the fast one becomes a step before 2.
This is coordinated with whoever removes it.

## Decisions

Recorded for the owner in
[using-end-to-end-choices](../issues/using-end-to-end-choices.md); E4 has
an issue of its own.

| # | Decision | Recommendation |
|---|---|---|
| E1 | How the generic `std::lifetime` reaches a core with no type parameters | A: a bounded bridge. Elaboration writes, per type lent, instances of the trusted lifetime declarations and of the two `exit`s, the latter with their bodies and checked. Names are keyed by the resolved type and are outside what a program can declare. Type parameters in the implemented core are separate, later work |
| E2 | What says how a trusted lifetime declaration runs | B: a tag in the format naming a table entry and its types; nothing reads a name |
| E3 | How `using` is typed without associated types | A, for a scope of a concrete type: from the implementation's own `enter`, the implementation checked as a whole, projections in programs rejected. `S: Scope` waits for associated types |
| E4 | How `std` writes a trusted declaration ([std-trusted-declarations](../issues/std-trusted-declarations.md)) | Its option A, `trusted "reason" fn ..;`, only for declarations the trust model lists, the reasons in the trust report |
| E5 | Where a use of a held place is rejected | A: in elaboration, by mode and overlap as tabled; the core's check stays the authority |
| E6 | The first slice | As listed. Several independent scopes in one statement are in; several places under one key are out |
| E7 | The order of work | Six stacked build pull requests, model first, tests in each, tests from source with elaboration; the merge gate on a checker that covers holds and scopes |
| E8 | What the core admits as a function with no body | `core.check.trusted`: a tagged entry of a table in the model and the checker, equal to its entry, or a C import that mentions nothing the table defines. Anything else is rejected |
| E9 | How a `RefMut` is read and written through, and whether its binding is `mut` | A and A1: `deref(&self)` and `deref_mut(&mut self)`, the reference kept; `using mut r` to write through it, by `values.local`. The decided example `using-lend-mut` changes to `using mut r` |

## Rules

To be added to the specification if this record is accepted.

| Rule | Says |
|---|---|
| `core.check.trusted` | A function with no body is a tagged entry of the checker's table of trusted declarations, equal to the entry instantiated at the types given, or an import that mentions no type or family the table defines. Only an entry has the entry's runtime behaviour; a scope's `enter` is one |
| `life.types` (extended) | `RefMut` has `deref(&self) -> &T` and `deref_mut(&mut self) -> &mut T`, each needing `&Alive(k)` |
| `ops.using` (extended) | The names a `using` binds are locals under `values.local`: immutable unless the pattern says `mut` |

One decided example changes with E9: `life-lend/using-lend-mut.accept`
binds `using mut r`. Its present text becomes a rejected example of
`values.local`. That is an expectation change, made only if the owner
accepts A1.

On acceptance, `trusted.lifetimes` and `trusted.memory` in the trust model
name the admission check as what detects a declaration that differs from
its rule. The rest
of the work implements `ops.using` and its sub-rules, `elab.hold`,
`life.types`, `life.alive-explicit`, `life.lend`, `life.lend.final`,
`ops.deref`, `ops.deref.dot` and `mod.std.trusted`, against
`core.check.hold`, `core.check.release`, `core.check.enter` and
`core.check.enter.token`.
