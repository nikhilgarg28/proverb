# 135. Contracts as parameters and results

[RFC 0135](../design/rfcs/0135-contracts-as-parameters.md) proposes these
rules, and none is implemented. They make `needs` and `gives` behave as the
parameters and results that they stand for. The table at the end lists what
changes in the existing rules.

## What a contract means

r[fn.contract.sugar]
A function with a contract means what the function means that has its
`needs` entries as further parameters, after the last one, and its `gives`
entries as further results, after the last one, each with the entry's name,
mode and type. A rule about parameters or results holds for entries.
There are three differences. An entry's type is `Fungible`
([fn.contract.entries](80-proposed-permissions-as-structs.md)). A call or a
return may leave an entry out, and it is then found
([fn.contract.find](18-proposed-fungible-contracts.md)). And `main` takes the
root permissions in `needs` and has no parameters
([fn.entry.roots](18-proposed-fungible-contracts.md)).

## What leaves a block

r[fn.contract.tail]
An expression whose value is that of an expression inside it also gives what
that expression gives. For a block, the block of a `using` included, this is
the last expression. For an `if` or a `match` it is the last expression of
each branch ([fn.contract.tail.branches](#what-leaves-a-block)). The entries
enter scope, or are named by a `let`, where the outer expression stands, as
if the call stood there. An entry whose type mentions a local of the block,
or the key of the `using`, does not leave the block. A `let` that names it is
an error, and otherwise it stays in the block like the entry of any other
call there.

```
fn stamp(t: Ticket) -> (r: u32) gives(Ticket) { 1 }

let r = { stamp(t) };                                     // the Ticket is in scope here
let r # s = if c { stamp(t) } else { stamp(t) };          // and here it is `s`
let r = { let q = stamp(t); q };                          // the Ticket stays in the block
```

r[fn.contract.tail.branches]
An `if` or a `match` gives the entries of its branches when every branch that
reaches its end gives entries of the same types and modes, in the same order,
once the value of the whole stands for the value of the branch. Otherwise
each branch keeps its entries, and a `let` that names one is an error. Where
the `if` or `match` is the last expression of a function's body, each branch
ends the function instead, as a `return` there does, and gives the function's
entries in its own way.

The value of a loop, a `try` block and a closure is not covered: a loop has a
`gives` of its own ([ops.loop.gives](40-proposed-loop-exits.md)), and the
other two build a value from their last expression.

## Results that hold places

r[fn.accessor.mixed]
A result list may hold places and owned values together, in any order. A
function whose result list or `gives` holds a place is an accessor. A caller
takes a mixed result apart where it is called, with a `let` that has a
pattern for each part, or uses one part of it, `f(x).0`. The result is not
kept whole in a variable, passed or stored, because a place is not a value.
An accessor may return such a call as its own result.

An owned part belongs to the caller at once and outlives the access. It is
moved out of the body as any result is, so taking it from a place that the
caller lends leaves that place not whole, and is an error. A logical part is
an owned part. A proof that mentions `final!` is known when the access ends,
as such an entry of `gives` is.

```
fn first(p: &Pair) -> (x: &u32, h: @(x === p.x)) { (p.x, _) }
fn open(p: &mut Pair, t: Ticket) -> (x: &mut u32, t: Ticket) { (p.x, t) }

let (x, h) = first(&p);                 // x names the place, h is a proof
let r = first(&p);                      // reject: `r` would hold a place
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
written. Several owned parts are one tuple. A proof or another logical part
is an entry of the core function's `gives`, which an accessor has already.
`o` is checked as the operand of `return` is ([core.check.return](13-core.md)),
before the places are checked to be whole. `v` is not part of the hold: it is
an ordinary local, it may be used while `x` is held, and `release x` does not
end it. Its type may mention the contents that the places have when the
caller receives them, and no `final`. At run time, the result is the
addresses of the places followed by the value, unless its type is erased.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `fn.contract.explicit` | After "A let binds only the entries exposed by the outermost operation on its right-hand side" add: "A block, an `if` or a `match` is no operation: it exposes what [fn.contract.tail](135-proposed-contracts-as-parameters.md) says it gives." |
| `fn.contract.final` | "In a `gives` block" becomes "In a `gives` block or the type of a result". In a parameter or a `needs` entry it stays an error. |
| `fn.contract.release` | "A proof entry written as a closure" covers a proof in the result list as well. |
| `fn.contract.modes` | Said of `needs` and `gives`: an entry of `gives` marked `&` or `&mut` is a place, as a result so marked is. |
| `fn.result.logical` | The last clause, that an accessor has no logical result, goes. |
| `fn.accessor` | "A function whose result has a mode" becomes "A function with a mode on a part of its result or on an entry of `gives`". |
| `fn.accessor.final`, `fn.accessor.yield` | Said of a proof in the result list as of an entry of `gives`. |
| `fn.accessor.one` | "Every component has its signature's mode" is said of the places. The last clause, that mixed forms are not admitted, goes. |
| `fn.pointer.from` | See below. |
| `syntax.fn` | ``contract = `..` \| (`mut`? name `:`)? type``. An entry has no condition. A function that may or may not hand something back returns an `Option`. |
| `core.syntax.functions`, `core.syntax.statements`, `core.check.accessor`, `core.check.return` | The forms and checks under [The core](#the-core). |

`fn.pointer.from` becomes:

> Where a function pointer type is expected, the name of a function gives its
> address if the function's signature is that type, it returns no place, and
> it has no type, const or logical parameter left open. The signature
> includes the contract ([fn.contract.sugar](#what-a-contract-means)): the
> parameters are followed by the entries of `needs`, and the results by those
> of `gives`. A result written as a list counts as its parts, and a function
> with no result has none. An entry whose type mentions a parameter, a result
> or another entry cannot be said in a pointer type, and the function then
> has no pointer. The address may be that of a function that the compiler
> makes, which calls this one. A `move` closure that captures nothing gives
> an address likewise.

```
fn tick(n: u32) -> u32 needs(&Abort) { n }
fn pass(n: u32) -> u32 needs(a: Abort) gives(Abort) { n # (a) }

let t: fn(u32, &Abort) -> u32 = tick;
let p: fn(u32, Abort) -> (u32, Abort) = pass;
```

The example of `static.mut` in chapter 3 has an entry with a condition.
RFC 0128 replaces that rule, and its `acquire` returns an `Option`.
