# 4. Functions

## `needs` and `gives` are sugar

`needs` and `gives` are sugar for a longer parameter list and a longer
result list. They exist so that a program does not have to thread the same
values through every call by hand. A call may leave an entry out, and the
value is then found by its type, so an entry's type must be `Fungible`
([fn.contract.entries](80-proposed-permissions-as-structs.md)). That is the
only extra requirement on an entry. In every other regard the language
treats an entry of `needs` as it treats a parameter, and an entry of `gives`
as it treats a result.

The two forms are consistent and not interchangeable. A function is called as it
is declared: with `fn f(a: A) needs(b: B)` a call is `f(a)` or `f(a) # (b)`,
and `f(a, b)` is an error. With `fn f(a: A, b: B)` it is the other way round.

*(informative)* Some rules do not follow this yet. They are listed in
[contracts-differ-from-parameters](../issues/contracts-differ-from-parameters.md).

## Declarations

r[fn.decl]
A function has type parameters, value parameters each with a mode, a result,
and optional `needs` and `gives` blocks.

```
fn halve(n: u32) -> (q: u32, rem: u32)
    gives(@(n === 2 * q + rem), @(rem < 2))
{ (n / 2, n % 2) }
```

r[fn.result.named]
A result may be named, as `-> (r: T)` or `-> (q: u32, rem: u32)`. The names
are in scope in the `gives` block.

r[fn.param.scope]
An ordinary parameter's type may mention earlier parameters, but not
later parameters or its own new binding. An existing outer name remains
subject to ordinary lookup.

r[fn.result.logical]
A function may return a logical value beside runtime ones, as in
`-> (a: Addr, lead: Lead<a, T>)`. Later results' types, and the `gives`
block, may mention it. This is how a function hands its caller a witness:
the value as a result, and the proof about it in `gives`.

A result list of several names is one dependent tuple
([types.tuple.dependent](81-proposed-dependent-tuples.md)): a later
result's type, and every `gives` entry, may name an earlier result. This
holds in every function, trusted or with a body, in `std` or not, and for
a result of any logical type, including an opaque one such as `Lifetime`
and an associated type such as `Self::Key`. So a body returns the whole
tuple, each part checked with the earlier parts' values in place of their
names, or ends in a call whose result is that tuple:

```
trait Mint {
    fn mint(&self) -> (key: Lifetime, r: Ref<key, u32>) gives(Alive<key>);
}

fn pass<M: Mint>(m: &M) -> (k: Lifetime, r: Ref<k, u32>) gives(Alive<k>) {
    m.mint()
}

fn rename<k: Lifetime>(r: Ref<k, u32>) -> (j: Lifetime, x: Ref<j, u32>) {
    (k, r)
}
```

A caller takes the tuple apart as it does any other, `let (k, r) # alive =
m.mint();`, and `r` and `alive` then have types that name `k`. A part it
does not name is still a value of its own: two calls give two keys, and a
part of one call never has the type of a part of the other.

What `gives` states is about the parts of the call's result, so a caller
that uses it takes the tuple apart at the call. The tuple may be kept whole
or returned, and its type then says only that there is such a key. So a key
of a `using` block may leave the block as a part of a tuple, where a value
whose type names the key may not ([ops.using.key](06-operations.md)). The
permission held at the key stays behind.

An implementation's method has the parts its trait's declaration has, in
the same order, each at the type the implementation gives the trait's
associated types. Its names for them, and for its logical parameters, are
its own, and stand for the trait's by position.

A function with a logical result has no function pointer, and an accessor
has no logical result ([fn.accessor.one](#declarations)).

## Contracts

r[fn.contract]
A `needs` block lists proofs and permissions the function takes from its
caller. A `gives` block lists those it returns. Each entry has an optional
name, an optional mode, and a type.

r[fn.contract.scope]
A named `needs` entry is in scope in subsequent entries of that clause,
in `gives`, and in the body. A named `gives` entry is in scope only in
subsequent entries of that clause. Neither binds its name in its own
type. Result and `gives` names introduce no implicit body locals: the
body must supply outgoing values, proofs and permissions independently
of their contract names. Named results retain the later-result scope of
`fn.result.logical` as well as their scope in `gives`.

r[fn.contract.only]
The blocks hold only proofs and permissions. They introduce no variables
other than names for their own entries. A value that a contract must mention
is an ordinary parameter or result; an index that the caller should not have
to write is an inferred generic parameter. A witness that the caller
uses only to prove something stays inside a proof and is reached by
matching ([logic.prop.match](05-logic.md)). A witness that the caller needs
as a value is a logical result ([fn.result.logical](#declarations),
[logic.prop.witness](05-logic.md)).

r[fn.contract.modes]
A permission in `needs` has a mode with the same meaning as for data:
unmarked is consumed, `&` is read-only use, `&mut` is exclusive use. A
permission taken by `&` or `&mut` is back with the caller when the function
returns.

r[fn.contract.discharge]
At a call, each proof in `needs` is discharged as a hole
([logic.hole](05-logic.md)). Each permission is found among the permissions
in scope by exact type. If none or more than one matches, the call is
rejected and the permission must be passed explicitly.

r[fn.contract.explicit]
`f(x) # (h, share)` passes `needs` entries explicitly, in order.
`f(x) # {own: share}` passes them by name. `let y # share = f(x);` binds `gives`
entries; `let y # (a, b) = f(x);` binds several. A let binds only the
entries exposed by the outermost operation on its right-hand side.
Parentheses used for grouping make no difference. To name entries from a
nested call, bind its result in a separate let. Entries not bound by name
enter the scope unnamed: proofs become known facts, and permissions become
available for later calls to find.

r[fn.contract.return]
When a function returns, each proof in `gives` is discharged as a hole and
each permission is found by exact type, with each named result
([fn.result.logical](#declarations)) replaced by the value the return
gives for it. An explicit proof is attached to the returned expression
with `#`.

r[fn.contract.release]
At an accessor return, a proof entry written as a closure binds one
snapshot per mutable result, in result order. Each parameter has type
`Snap<T>` for the corresponding `&mut T`. Shared results add no binder.
The proof is applied to the arbitrary snapshots used to restore those
places and checked against the guarantee at release. These names are
local to the proof. They cannot be used by runtime code.

r[fn.contract.final]
In a `gives` block, `final!(x)` names the value that the `&mut` parameter `x`
has when the function returns, and `x` alone names its value at entry.

```
fn bump(n: &mut u32)
    needs(@(n < 100))
    gives(@(final!(n) === n + 1))
{ n += 1; }
```

r[fn.contract.ordinary]
A proof may also be an ordinary parameter or result. The choice between the
two channels is one of convention.

r[fn.contract.optional]
Contracts are optional. A function without one promises nothing. A call to a
function with a `needs` block must discharge it whatever the caller is.

## Accessors

r[fn.accessor]
A function whose result has a mode is an accessor. `-> &T` yields a
read-only place; `-> &mut T` yields an exclusive one; a plain `-> T` returns
an owned value. The places the accessor borrowed stay borrowed for as long
as the yielded place is in use.

```
impl<T> Vec<T> {
    fn at(&self, i: usize) -> (e: &T)
        needs(@(i < self.len()))
        gives(@(e === self[i]))
    { range_at(self.buf, i) # (&self.init) }

    fn at_mut(&mut self, i: usize) -> (e: &mut T)
        needs(@(i < self.len()))
        gives(@(e === self[i]),
              @(final!(self) === self.update(i, final!(e))))
    { range_at_mut(self.buf, i) # (&mut self.init) }
}
```

r[fn.accessor.final]
In the `gives` block of an accessor with result `-> (e: &mut T)`, `e` is the
value in the yielded place when the caller receives it, and `final!(e)` is
the value the caller leaves there.

r[fn.accessor.yield]
A fact in that block that mentions no `final` holds when the caller
receives the place, and the caller may use it at once. A fact that mentions
`final` holds when the access ends. An accessor that does not state what
the yielded place first holds promises nothing about it.

r[fn.accessor.origin]
The place an accessor yields must come from its caller. The result
expression of an accessor body must be rooted in one of:

- a parameter taken by `&` or `&mut`, or a part of one;
- a constant, a static ([static.read](03-values-and-places.md)), or a string
  or byte literal;
- an alias of a place so rooted ([values.alias.result](03-values-and-places.md));
- the place yielded by another accessor call whose borrowed arguments are
  themselves so rooted;
- storage reached through a permission that the accessor holds by `&` or
  `&mut` in its `needs` block, or borrows from a parameter.

A local of the accessor, including a parameter taken by value, is never a
root. A `&mut` result needs a root held by `&mut`.

```
fn bad() -> &u32 { let x = 7u32; x }                       // reject: fn.accessor.origin
fn pick(p: &Pair, first: bool) -> &u32 {
    if first { p.a } else { p.b }                          // accept
}
```

r[fn.accessor.one]
An accessor yields one place, or a tuple of places:
`fn split_at_mut(&mut self, mid: usize) -> (&mut [T], &mut [T])`.
Every component has its signature's mode and satisfies the origin and
exclusivity rules. Coexisting exclusive results must be disjoint. The
results remain second-class places; this rule does not admit mixed
owned-value/place result forms.

r[fn.accessor.restore]
One parent hold connects all results of an accessor invocation to its
borrowed arguments. Before it ends, every derived hold has ended, every
exclusive result is whole, and all yielded parts and retained remainder
are accounted for, with origins and extents preserved. The accessor's
checked restoration re-establishes every borrowed parent's required type,
permissions and invariants from final contents. Only then are the parent
arguments available and the accessor's final facts established. Its body
must justify this restoration for every mutation its result types and
modes permit; disjointness alone does not preserve a cross-field invariant.
No hidden caller obligation or stale proof may justify restoration.

Nested accessors restore their inner views before their parent view.
Restoring a slice split returns access to the original storage, not a
concatenated copy. If an accessor passes a yielded place to its caller,
the dependent restoration obligations pass with the hold. Hold bookkeeping
and restoration evidence are static and introduce no runtime borrow flags.

## Methods

r[fn.method]
A function in an `impl` block whose first parameter is `self` is a method.
`self` has a mode like any parameter.

r[fn.method.receiver]
A receiver may instead be given a type that implements `Deref` with target
`Self`: `fn iter<k: Lifetime>(self: Ref<k, Self>)`. The method is then
called on a value of that type, which it takes by value.

## Function pointers

r[fn.pointer]
`fn(P1, .., Pn) -> R` is the type of the address of a function. Each `Pi` is
a parameter type with its mode. `R` is a value type and may be omitted. A
value of this type is `Copy`, has the size of a pointer, is never null, and
needs no permission.

```
fn double(x: u32) -> u32 { x * 2 }

let mut f: fn(u32) -> u32 = double;
let ops: [fn(&mut Vm, u8); 2] = [op_push, op_pop];
ops[code](&mut vm, arg);
```

r[fn.pointer.from]
Where a function pointer type is expected, the name of a function gives its
address if the function has that signature, has no `needs` or `gives`
block, returns a value, and has no type, const or logical parameter left
open. A `move` closure that captures nothing gives one likewise.

r[fn.pointer.call]
`f(a1, .., an)` calls the function whose address `f` holds. The checker
knows the types of the parameters and the result and nothing more.

r[fn.pointer.limits]
Function pointers are not compared. A function pointer is not called in
logical code and has no model.

r[fn.pointer.closure]
A function, or a function pointer, may be passed where a `move` closure is
expected ([fn.closure.move.trait](#closures-and-callbacks)). Its
`Needs` is `()`.

*(informative)* A pointer type states no contract, but its result type may
carry a proof or a permission in a field, and a parameter that needs a
permission to another is one struct. What cannot be said is a fact relating
the result to an argument; a function that needs that takes a generic
parameter bounded by a trait.

r[fn.pointer.extern]
`extern fn(P1, .., Pn) -> R` is the type of the address of a function with
the C ABI ([trust.abi](11-trust-and-c.md)). It is a different type from
`fn(..) -> R` and nothing converts between them. `Option<extern fn(..)>` is
a nullable pointer.

## Closures and callbacks

r[fn.closure]
A closure is written `|params| body`. It captures places from its
environment by `&` or `&mut`, as its body uses them. Its parameters take no
mode markers; their modes come from the closure type it is checked against.

r[fn.closure.no-consume]
The body of a closure written without `move` does not move out of a
captured place, consume a captured permission, or otherwise leave a capture
less than whole. Each call therefore finds the captures as the one before
left them, and the closure may be called any number of times, including
none. Code that must consume something when called is a `move` closure
passed through a trait whose method takes `self`
([fn.closure.move.trait](#closures-and-callbacks)).

r[fn.closure.second-class]
A closure written without `move` does not escape. It may be passed to a function and called. It
cannot be stored in a field, returned, or kept after the call it was passed
to returns.

r[fn.closure.type]
A closure type is written `|A, &B, &mut C| -> R`. It carries no contract
blocks. A permission a closure needs is an ordinary parameter of it, and a
permission it gives back is part of its result.

r[fn.closure.move]
`move |params| body` is a closure that owns what it captures. It is an
ordinary value of a type that has no name: it may be stored in a field,
moved, and kept after the function that made it returns.

r[fn.closure.move.capture]
Each place the body mentions is moved into the closure where the closure
is written, or copied if its type is `Copy`, as a move of that place would
be. Mentioning a field moves that field and leaves its struct open
([values.open.move](03-values-and-places.md)). A place held by `&` or
`&mut`, and an alias, cannot be captured. A value that stands for a borrow
without being one, such as a `Ref<k, T>` or a handle, can be, and so can a
permission.

r[fn.closure.move.class]
The closure's type is a struct whose fields are its captures. It is `Copy`
if every capture is, `!Discard` if any capture is not `Discard`, and
otherwise move-only and dropped field by field. Its class follows from its
captures because it has no declaration on which to write one.

r[fn.closure.move.trait]
Where a type parameter bounded by a trait with exactly one method is
expected, a `move` closure implements that trait with its body as the
method. The method's receiver says how the body sees the captures and how
often the closure may be called: `self` by value and once, `&mut self` by
`&mut` and many times, `&self` by `&` and many times. The method's `needs`
and `gives` blocks apply to the body. Associated types of the trait are
taken from the body.

```
trait Entry<W> { type Out; fn run(self, w: &mut W) -> Out; }

io.spawn(move |io| { let _ = handle(io, conn); })
// a struct { conn: Conn } that implements Entry<I>, with the body as run
```

r[fn.closure.function]
A closure may stand where a trait is expected that has two members, a method that gives a `bool` and an
`open logic fn` that gives a `Prop`, if the method's only guarantee is that they agree:

```proverb
open logic fn f(c: ModelOf<Self>, p: ModelOf<P>) -> Prop;
fn m(&self, p: &P) -> (r: bool) gives(@(r === true <==> Self::f(self, p)));
```

The method may have more parameters, and `f` then has them too, in the same order. The compiler writes `f`
from the closure's body, by reading the body as a term of the logic, where a name means its model
(chapter 218):

- a parameter, a captured name, a field of one of them, a constant and a literal are their models;
- a comparison, `!`, `&&`, `||`, `if`, `match` and `matches!` are those of the logic, and `b` alone is
  `b === true`;
- `+`, `-`, `*`, `/` and `%` are those of the models, where the method's own `needs` for them are proven as in
  any body, and `a as T` is the model that the conversion gives;
- a call of a function whose `gives` states its result, as `r === e` or `r === true <==> p`, is that `e` or `p`;
- a block with `let`s is its last expression, with the names replaced.

If a part of the body has no such reading, it is an error at that part. The proof that the method keeps its
guarantee is then checked as any other, so a wrong reading is an error too. `f` is open, as the trait says, so
the code that has the closure knows what it stands for.

A closure that lists only values is itself a value, which implements the trait and may be kept. One that borrows
what it lists may be given to a function that keeps it no longer than the call (`fn.closure.second-class`). A
program can also
implement the trait for a type of its own and write `f` itself.

r[fn.closure.move.needs]
When the trait's method has `needs(&N)` for an associated type `N`, a
`move` closure's `N` is the tuple of the permissions its body borrows from
the context in which the closure is written. The body may borrow them
shared only. A function that keeps a closure beyond the scope of any
permission requires `F::Needs = ()`.

```
trait Pred<T> { type Needs; fn test(&self, x: &T) -> bool needs(&Needs); }

using allowed.lend() as allowed {                  // Alive(k) is in the context
    let keep = move |id: &Id| allowed.contains(id); // Needs = (Alive(k))
}
```

r[fn.closure.move.unnamed]
A `move` closure's type cannot be written. A function cannot declare one as
its result; it takes one through a generic parameter, or returns a named
struct that implements the trait. A `move` closure may be passed where
a closure type is expected.

r[fn.closure.forward]
A function may pass a closure it was given on to a function it calls, and
may mention it in a closure it passes. The closure still does not escape:
every such use ends before the function that received it returns.

r[fn.closure.generic]
A closure type may take a logical generic parameter:
`|k: Lifetime, r: Ref<k, T>, alive: &Alive(k)| -> R`. The caller of the
closure chooses the value.

r[fn.closure.result]
A closure's result type may depend on its parameters and, in a tuple result,
on earlier components.
`|p: Ptr<T>, c: Cell<T>(p.addr)| -> (R, Cell<T>(p.addr))`
