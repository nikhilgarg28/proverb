# 135. Contracts as parameters and results

[RFC 0135](../design/rfcs/0135-contracts-as-parameters.md) proposes these
rules, and none is implemented. They make `needs` and `gives` behave as the
parameters and results that they stand for. The table at the end lists what
changes in the existing rules.

## What a contract means

r[fn.contract.sugar]
The language treats an entry of `needs` as it treats a parameter that comes
after the last one, and an entry of `gives` as it treats a result that comes
after the last one, with the entry's name, mode and type. A rule about parameters or
results holds for entries. The two are declared and called differently: a call
passes arguments in parentheses and entries after `#`, and passing
one in the other's place is an error ([fn.contract.explicit](04-functions.md)).
An entry also differs in what follows from its being left out of a call, and in two
places where the language gives permissions a source:

- An entry's type is `Fungible`
  ([fn.contract.entries](80-proposed-permissions-as-structs.md)).
- A call or a return may leave an entry out, and it is then found
  ([fn.contract.find](18-proposed-fungible-contracts.md)). A generic parameter
  is not inferred from an entry that is left out
  ([fn.contract.determined](18-proposed-fungible-contracts.md)).
- `main` takes the root permissions in `needs` and has no parameters
  ([fn.entry.roots](18-proposed-fungible-contracts.md)).
- A defined `extern fn` may state propositions in `gives`, which are facts for
  its Proverb callers and no part of what crosses the boundary
  ([trust.abi.definition](11-trust-and-c.md)).

## What leaves a block

r[fn.contract.tail]
An expression whose value is that of an expression inside it hands on the
entries that this one gives. For a block, the block of a `using` included, it
is the last expression. For an `if` with an `else`, or a `match`, it is the last expression of
each branch ([fn.contract.tail.branches](#what-leaves-a-block)). The entries
enter scope, or are named by a `let`, where the outer expression stands, as
if the call stood there. Some entries stay in the block, like those of any
other call there:

- one whose type, with the value of the whole in place of the call's result,
  mentions a local of the block, the key of the `using`, or an entry that stays;
- a borrowed entry, `gives(&T)`, and a fact about `final!` of an accessor,
  whose access ends inside the block;
- one that an empty place of the `using` takes: for
  [ops.using.deed](06-operations.md), the source does not name what the
  block's last expression gives, even where a `let` outside names entries.

A `let` that names an entry that stays is an error. This rule moves named
entries, and unnamed ones that are not proofs. What is known without a name
about a value or a place after a block is as before: an unnamed proof about a
local still tells what it tells of the block's value.

```
fn stamp(t: Ticket) -> (r: u32) gives(Ticket) { 1 }

let r = { stamp(t) };                                     // the Ticket is in scope here
let r # s = if c { stamp(t) } else { stamp(t) };          // and here it is `s`
let r = { let q = stamp(t); q };                          // reject: the block would discard it
```

r[fn.contract.tail.branches]
Of the entries of an `if` or a `match`, those that are proofs and those that
are not are looked at apart. Each of the two lists is handed on when every
branch that reaches its end gives the same one: the same types and modes in
the same order, compared as they read after the merge, with the value of the
whole in place of the value of the branch. A type that mentions the content
of a place that a branch has written is not the same as any other. A `let`
names the entries that are handed on, in the order that the first of those
branches gives them. The other entries stay in their branches, and naming one is an
error. Facts without a name pass the merge as before
([elab.join](14-elaboration.md)).

A function's body ends in its last expression, and, where that is a block,
an `if`, a `match` or a `using`, in the last expressions of these, and so on. Each of
these ends the function as a `return` there does. So they need not agree, and
each may give the function's entries in its own way, `v # (t)` included. In any
other block, `v # (t)` is an error, as it is today.

The value of a loop, a labeled block, a `try` block and a closure is not
covered. A loop has a `gives` of its own
([ops.loop.gives](40-proposed-loop-exits.md)), several ways may arrive at the
end of a labeled block ([ops.block.label](97-proposed-loop-labels.md)), and the
other two build a value from their last expression.

## Results that hold places

r[fn.accessor.mixed]
A result list may hold places and owned values together, in any order. A
function whose result list or `gives` holds a place is an accessor. A caller
takes a mixed result apart where it is called. A `let` with a pattern for each
part does so. A mode before the call, `= &mut f(..)`, says how the places are
taken, and their names are then aliases, as for one place
([values.alias.tuple](03-values-and-places.md)). With no mode each place is read, as in
`let x = f(..);`, and the access ends with the `let`. An owned part is bound as
a value either way. `f(x).0` uses one part: it is a place if the part is, the
other owned parts are dropped at the end of the statement, and it is an error
if one of them is linear. The result is not kept whole in a variable, passed
or stored, because a place is not a value. An accessor may return such a call
as its own result.

An owned part belongs to the caller at once and outlives the access. It is
moved out of the body as any result is, so taking it from a place that the
caller lends leaves that place not whole, and is an error. Its type may mention
what a place holds when the caller receives it. A logical part is an owned
part. A proof or permission
whose type mentions `final!` is not: the caller has it when the access ends, as it has such
an entry of `gives`. A borrowed entry of `gives` ends with the access, too.

```
fn first(p: &Pair) -> (x: &u32, h: @(x === p.x)) { (p.x, _) }
fn open(p: &mut Pair, t: Ticket) -> (x: &mut u32, t: Ticket) { (p.x, t) }

let (x, u) = &mut open(&mut p, t);      // x names the place, u owns the ticket
let (x, h) = first(&p);                 // x is a copy
let r = first(&p);                      // reject: `r` would hold a place
open(&mut p, t).0 = 1;                  // reject: the ticket would be discarded
```

## The core

The result of a core function gets one owned part after its places:

```
R ::= val T | (B T, .. ; T)                   owned, or one or more places and an owned value
s ::= return places (p..; o; t..)             yield places and move one value out
    | hold x, v = f(arg..; a..) -> (y..) apart (t..); s
                                              hold the places; v is a new local that owns the value
```

`T` is `()` where there is no owned part, and `; ()` and `, v` are then not
written. Several owned parts are one tuple. A proof is an entry of the core
function's `gives`, and any other logical part is one of its logical results,
which an accessor may now have. The hold binds these first, so the types of the
places, of `v` and of `ys` may mention them. `T` and `ys` may also mention the
contents that the places have when the caller receives them, `ys` and the
entries of the release may mention `v`'s content at the call, and `T` never mentions a `final`.
`o` is checked as the operand of `return` is
([core.check.return](13-core.md)), before the places are checked to be whole.
`v` is not part of the hold: it is an ordinary local, declared after the
places, it may be used while `x` is held, and `release x` does not end it. At
run time, the result is the addresses of the places followed by the value,
unless its type is erased.

A proof or permission whose type mentions `final!`, in the result list of any function,
accessor or not, is an entry of the core function's `gives`. The core needs no `final` in a result
type. Where the caller keeps such a list whole, elaboration builds the tuple
from the result and the entry, and its type speaks of the contents at the
return, whatever is written later.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `fn.contract.explicit` | After "A let binds only the entries exposed by the outermost operation on its right-hand side" add: "A block, an `if` or a `match` is no operation: it exposes what [fn.contract.tail](135-proposed-contracts-as-parameters.md) says it hands on." |
| `fn.contract.final` | "In a `gives` block" becomes "In a `gives` block, or in the type of a part of a result list that is itself a proof or a permission". Inside any other part, `Option<@(..)>` included, `final!` is an error. In a parameter or a `needs` entry it stays one. |
| `fn.contract.release` | "A proof entry written as a closure" covers a proof in the result list as well. |
| `fn.contract.modes` | Said of `needs` and `gives`: an entry of `gives` marked `&` or `&mut` is a place, as a result so marked is. |
| `fn.result.logical` | The last paragraph becomes: "A function with a logical result that is neither a proof nor a permission has no function pointer." |
| `types.tuple.dependent` | "Mentioning a `mut` local or a `&mut` parameter in such a type is rejected" gets "except in a function's result list, where a `&mut` parameter stands for its value at entry and `final!` of it for its value on return". |
| `fn.accessor` | "A function whose result has a mode" becomes "A function with a mode on a part of its result or on an entry of `gives`". |
| `fn.accessor.final`, `fn.accessor.yield` | Said of a proof in the result list as of an entry of `gives`. |
| `fn.accessor.origin` | Said of the parts that are places. |
| `fn.accessor.one` | "Every component has its signature's mode" is said of the places. The last clause, that mixed forms are not admitted, goes. |
| `values.alias.tuple` | An owned part of a mixed result is bound as a value ([fn.accessor.mixed](#results-that-hold-places)). |
| `fn.pointer.from` | See below. |
| `syntax.fn` | ``contract = `..` \| (`mut`? name `:`)? type``. An entry has no condition, and a named entry may be `mut`, as a parameter may. A function that may or may not hand something back returns an `Option`. |
| `core.syntax.functions`, `core.syntax.statements`, `core.check.accessor`, `core.check.accessor-def`, `core.check.accessor.pass`, `core.check.return`, `core.check.release` | The forms and checks under [The core](#the-core). |
| `core.check.call` | "and an accessor has none", said of logical results, goes. |
| `core.check.fn-address` | "`g` has no `needs` and no `gives` block" stays. Where the function has one, elaboration takes the address of a function that it makes, which has none and calls `g`. |
| `elab.table`, `elab.join` | An entry that leaves a block or a merge is a parameter of the join point, as a value of its type assigned in every branch is. |
| `elab.accessor-extent` | The owned part of a mixed result is bound before the statement that uses the place, and is no part of the extent. |

`fn.pointer.from` becomes:

> Where a function pointer type is expected, the name of a function gives its
> address if the function's signature is that type, it returns no place, and
> it has no type, const or logical parameter left open. The signature
> includes the contract ([fn.contract.sugar](#what-a-contract-means)): the
> parameters are followed by the entries of `needs`, and the results by those
> of `gives`. A result written as a parenthesized list, with or without names,
> counts as its parts. Any other result is one part, and a function with no
> result has none. One part alone is that type and not a tuple. A `needs` entry
> whose type mentions a parameter or another entry, and a `gives` entry whose
> type mentions a parameter, cannot be said in a pointer type, and the function
> then has no pointer. A `gives` entry may mention an earlier result, as a part of a
> tuple type may. The address may be that of a function that the compiler
> makes, which calls this one. A `move` closure that captures nothing gives
> an address likewise.

`fn.pointer.closure` does not change: a function with a contract is not
passed where a closure is expected.

```
fn tick(n: u32) -> u32 needs(&Abort) { n }
fn pass(n: u32) -> u32 needs(a: Abort) gives(Abort) { n # (a) }

let t: fn(u32, &Abort) -> u32 = tick;
let p: fn(u32, Abort) -> (u32, Abort) = pass;

fn digit(n: u32) -> (r: u32) gives(@(r < 10)) { n % 10 }
let d: fn(u32) -> (r: u32, @(r < 10)) = digit;
```

The example of `static.mut` in chapter 3 has an entry with a condition.
RFC 0128 replaces that rule, and its `acquire` returns an `Option`.
