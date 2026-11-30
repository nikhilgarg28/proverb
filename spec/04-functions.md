# 4. Functions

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

r[fn.result.logical]
A function may return a logical value beside runtime ones, as in
`-> (a: Addr, lead: Lead<a, T>)`. Later results' types, and the `gives`
block, may mention it. This is how a function hands its caller a witness:
the value as a result, and the proof about it in `gives`.

## Contracts

r[fn.contract]
A `needs` block lists proofs and permissions the function takes from its
caller. A `gives` block lists those it returns. Each entry has an optional
name, an optional mode, and a type.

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
`f(x) # (h, tok)` passes `needs` entries explicitly, in order.
`f(x) # {own: tok}` passes them by name. `let y # tok = f(x);` binds `gives`
entries; `let y # (a, b) = f(x);` binds several. Entries not bound by name
enter the scope unnamed: proofs become known facts, and permissions become
available for later calls to find.

r[fn.contract.return]
When a function returns, each proof in `gives` is discharged as a hole and
each permission is found by exact type. An explicit proof is attached to the
returned expression with `#`.

r[fn.contract.final]
In a `gives` block, `final(x)` names the value that the `&mut` parameter `x`
has when the function returns, and `x` alone names its value at entry.

```
fn bump(n: &mut u32)
    needs(@(n < 100))
    gives(@(final(n) === n + 1))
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
        gives(@(final(self) === self.update(i, final(e))))
    { range_at_mut(self.buf, i) # (&mut self.init) }
}
```

r[fn.accessor.final]
In the `gives` block of an accessor with result `-> (e: &mut T)`, `final(e)`
is the value the caller leaves in the yielded place. The block holds when
the access ends.

r[fn.accessor.origin]
The place an accessor yields must come from its caller. The result
expression of an accessor body must be rooted in one of:

- a parameter taken by `&` or `&mut`, or a part of one;
- a constant, or a string or byte literal;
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

## Methods

r[fn.method]
A function in an `impl` block whose first parameter is `self` is a method.
`self` has a mode like any parameter.

## Closures and callbacks

r[fn.closure]
A closure is written `|params| body`. It may capture places from its
environment by `&` or `&mut`, and values by move. Its parameters take no
mode markers; their modes come from the closure type it is checked against.

r[fn.closure.second-class]
A closure does not escape. It may be passed to a function and called. It
cannot be stored in a field, returned, or kept after the call it was passed
to returns.

r[fn.closure.type]
A closure type is written `|A, &B, &mut C| -> R`. It carries no contract
blocks. A permission a closure needs is an ordinary parameter of it, and a
permission it gives back is part of its result.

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
