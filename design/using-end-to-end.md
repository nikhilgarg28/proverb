# `using`, from source to a running program

- **Status:** proposed

How a program that contains `using` gets through every stage of the
compiler. The statement's meaning is settled ([scopes](scopes.md),
`ops.using`), and so are the core's rules for it
([core contents](core-contents.md), `core.check.hold`, `core.check.enter`,
`core.check.enter.token`). This record adds no rule. It decides what the
stages between the two do, what `std::lifetime` must declare, and in what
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
| Core, Lean model | Done: `hold`, `hold` of an accessor call, `release`, `enter`, the pinned token, with litmus and random programs. The lifetime library is a set of trusted declarations made per type by a helper (`lifetimeDecls`), named `lend.T`, `Lending.enter.T`, `Ref.deref.T` and so on, and the interpreter runs them by those names | Lending anything but `u32` and one linear struct in the tests; three litmus programs for rules no program rejects alone |
| Core, compiler | The checker the compiler uses covers no hold and no scope. A program with a scope is sent to the reference checker, which covers them | The fast checker must cover holds and scopes before the reference checker is removed ([two core checkers](../issues/two-core-checkers-in-the-compiler.md)) |
| Erase, C, Cranelift | Done for core programs in the model's naming: a hold is an alias, `enter` takes the address of the held place, `exit` is nothing, `deref` is a load through the pointer | Nothing new is expected; it has only been run on core files, never on output of elaboration |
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

`check` above becomes:

```
fn check(c: & Counter) -> u32 {
    hold e = lend.Counter(&c);
    enter r := Lending.enter.Counter(&e) -> (k, a);
    var t: bool;  t := over(copy r; &a) [k];
    case t {
        true  => { Lending.exit.Counter(&e; a) [k]; release e; return 1 }
        false => { }
    }
    Lending.exit.Counter(&e; a) [k]; release e;
    return 0
}
```

`using r = n.lend_mut()` is a hold of the accessor's `&mut` result and a
shared hold of that, entered, as the model's litmus programs write it.

The block form is the statement form in a block of its own
(`ops.using.block`). `using (k, r) = e;` names the key, which is otherwise
an invented name. `using (a, b) = (e1, e2);` is two entries
(`ops.using.pattern`).

### The lifetime library in the core program

`std::lifetime` declares the types and functions of `life.types` and
`life.lend` once, generically. The implemented core has no type
parameters. Three ways to connect them:

- **A. Elaboration writes one copy of each trusted declaration per type
  lent**, in the naming the model already uses (`Lending_T`, `Ref_T`,
  `lend.T`, `Lending.enter.T`, `Lending.exit.T`, `Ref.deref.T` and the
  `Mut` ones), and adds the two `enter`/`exit` pairs to `scopes`. Nothing
  changes in the model, the checkers, the format or the backends: programs
  from source look like the litmus programs they were tested on. Cost:
  this is specialization before checking, which
  [the compiler plan](compiler.md) rules out. It is harmless here because
  a trusted declaration has no body to check twice, but it does nothing
  for a generic function with a body, and the naming convention becomes
  something elaboration and the backends share by agreement.
- **B. Implement `core.syntax.decls` and `core.check.interface` first**:
  type parameters, interfaces and implementations in the model, both
  checkers, the format and erasure. Then `std::lifetime` goes into the
  core as written and `Scope` is a real interface there. This is the core
  the specification describes and all generic code needs it. Cost: it is
  the largest piece of core work outstanding, it has open questions of its
  own ([core-impl-member-signature](../issues/core-impl-member-signature.md)),
  and `using` waits behind all of it.
- **C. Keep the lifetime types built into the compiler's core** (`Ref`,
  `Deref`, `Lend`, which the format still carries). Rejected: the accepted
  core has none of them, and they are to be removed.

A is recommended, as a stage on the way to B and stated as one: only
trusted declarations of `std` are copied per type, and a generic function
of the program with a type parameter stays P0300 until B. A function
generic only in a lifetime, such as `over` above, needs no type parameter:
`k` is a logical parameter, which the implemented core has.

### What runs

A trusted declaration has no body, so something must say what it does at
run time. Today the eraser and the model's interpreter decide by the
function's name: `lend.` yields the place, `Lending.enter.` its address,
`Ref.deref.` a load. Two ways to carry on:

- **A. Keep the names.** No source name contains a `.`, so no function of
  a program can collide with one, and the eraser already requires such a
  function to have no body and to be listed in `scopes`. Cost: a core file
  written by hand can claim a name; the binding is a convention, not data.
- **B. Mark it in the format**: a field on a function with no body that
  names its runtime primitive, written by elaboration from a table of the
  declarations of `std::lifetime`, read by the interpreter and the eraser.
  Cost: a schema change, made in the model first.

A is recommended for the first slice, since it changes nothing that is
tested. B is the right end state and belongs with the work that puts the
memory primitives' declarations in `std`, which need the same thing.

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
  `Scope` is an error at the `using`.
- **B. Associated types in general**, with `Scope` as their first user.
  Cost: projection and normalization in the type checker and its Lean
  reference, for one interface.

A is recommended. It gives the same types as B for every program, so B can
replace it without changing what is accepted.

The rest is not particular to `using` but nothing with a `Ref` in it type
checks without it: a permission family applied to an index (`Alive(k)`) is
a type of permissions; `k: Lifetime` is a logical parameter and may appear
in types; `*r`, `r.f` and `r.m()` go through `Deref` and `DerefMut`
(`ops.deref`, `ops.deref.dot`); a local declared outside the block whose
type mentions the block's key is rejected (`ops.using.key`).

### `std::lifetime`

The module declares, as chapter 10 gives them: `Lifetime`, `Alive`,
`Dead`, `Ref`, `RefMut`, `Lent`, `Scope`, `Lend`, `LendMut`, `Lending`,
`LendingMut`; the two implementations of `Scope`; `get` and `deref` on
`Ref`; `deref` on `RefMut`, which yields the place by `&mut`; `end`. Of the eleven rules,
the first slice needs *Lend held*, *Read*, *Open* and *End*. The other
seven are declared with their contracts and reach no core program until a
program calls one.

Each is a trusted declaration, so the module cannot be written until
[std-trusted-declarations](../issues/std-trusted-declarations.md) is
decided. This record recommends its option A,
`trusted "reason" fn f(..) ..;`: it is the form an imported function's
contract already has, a build's report lists the reason beside the C ones,
and it cannot be confused with a body still to be written. `exit` is not
trusted: its body is `end(alive)`.

No trust is added. Every declaration is one of the rules
`trusted.lifetimes` already names.

### Errors

A core rejection is the compiler's bug, so each way a `using` can be wrong
needs a check before the core, with its own code and page.

| Mistake | Rule | Checked in |
|---|---|---|
| The scope expression's type does not implement `Scope` | `ops.using` | Type check |
| `enter` or `exit` called by name | `ops.using.only` | Type check |
| The key leaves the block in a type | `ops.using.key` | Type check |
| The token moved, consumed, stored or passed by value | `ops.using.token` | Elaboration: the token is a known name, and the only by-value use it may have is the exit elaboration writes |
| The held place assigned, moved or borrowed `&mut` in the block | `ops.using` step 3 | Elaboration, for a place it can name: a local, a parameter or a field of one |

The last row is the first ownership check in the front end. Elaboration
does not check moves yet; a use after a move is found by the core and
reported as P0301 with the core's message. The choice for holds:

- **A. Check them in elaboration now**, for the places the slice can lend.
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
- the statement form, the block form with its value, the key named by
  `using (k, r) = ..`, and a tuple pattern of scopes;
- `return`, `break` and `continue` out of the block, and a `using` in a
  loop body;
- `*r` read and written, `r.f` read, `r.get()`;
- `r` passed to a function with `<k: Lifetime>` and `needs(&Alive(k))`,
  the permission argument found by elaboration.

Not in it, each reported as P0300 where written: `?` out of a scope
(`Option` and `Result` are not elaborated); lending a tuple of places and
`split` (`life.lend.several`); `for x in &p` (`ops.for.lend`); a closure
that captures a `Ref`; a `Ref` stored in a struct or a collection; an
implementation of `Scope` in a program; a function with a type parameter.
Aliases, `let x = &p;`, use the same stack entry without the `enter` and
are the natural next step, but are not needed here and are left out.

### Order of work

Each line is one build pull request, stacked in this order. The model
comes first, as for every feature.

| | Work | Depends on |
|---|---|---|
| 1 | Model: `lifetimeDecls` used at a struct with fields and through a field place; random programs with `lend_mut` and with a `using` in a loop; litmus programs for the three rules no program rejects alone (an outer hold released while an inner one keeps it, a scope exited by another implementation's `exit`, a `case` on a `bool` with an arm missing) | – |
| 2 | `std::lifetime` written; its names leave `PLANNED` | The trusted-declaration decision |
| 3 | Type check: permission types, lifetime parameters, `using`, `Deref`, the key's scope; the Lean reference for types kept in step | 2 |
| 4 | Elaboration: logical parameters and results, permission parameters and arguments, accessor calls as holds, the stack entry for a scope, the lifetime library's declarations per type, the two checks above | 3 |
| 5 | From source: new programs under `litmus/ops-using/` and `litmus/life-lend/` for the slice, with `run` lines, built by both backends and compared with the model's interpreter | 4 |

One dependency is outside this plan. A core program with a scope is
checked by the reference checker today. If that checker is removed before
the fast one covers holds and scopes, step 4 has no checker to hand its
output to. Whoever removes it needs holds, `enter` and the pinned token in
the fast checker first.

## Decisions

| # | Decision | Recommendation |
|---|---|---|
| E1 | How the generic `std::lifetime` reaches a core with no type parameters | A: elaboration copies each trusted declaration per type lent, in the model's naming. Type parameters and interfaces in the implemented core are separate, later work |
| E2 | What says how a trusted lifetime declaration runs | A: the name, as now. A field in the format later, with the memory primitives |
| E3 | How `using` is typed without associated types | A: from the implementation's own `enter`; the associated types are checked against it and never projected through |
| E4 | How `std` writes a trusted declaration ([std-trusted-declarations](../issues/std-trusted-declarations.md)) | Its option A, `trusted "reason" fn ..;` |
| E5 | Where a use of a held place is rejected | A: in elaboration, for the places the slice can lend; the token and key rules in the front end in any case |
| E6 | The first slice | As listed: `lend` and `lend_mut` of a local, parameter or field; both forms; `return`, `break`, `continue`; `*r`, `r.f`, `get`; lifetime-generic helpers. No `?`, tuples, `for`, closures, stored references, user scopes or aliases |
| E7 | The order of work | Five stacked build pull requests, model first |

## Rules

None added or changed. The work implements `ops.using` and its
sub-rules, `elab.hold`, `life.types`, `life.alive-explicit`, `life.lend`,
`life.lend.final`, `ops.deref`, `ops.deref.dot` and `mod.std.trusted`,
against `core.check.hold`, `core.check.release`, `core.check.enter` and
`core.check.enter.token`.
