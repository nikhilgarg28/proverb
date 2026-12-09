# 32. Proposed: `with` blocks (RFC 0030)

**Every rule in this chapter is proposed by
[RFC 0030](../design/rfcs/0030-with-blocks.md). None is accepted and none
is implemented.** If the RFC is accepted, the `ops.with` rules replace the
`ops.using` rules of chapter 6 under "Scopes", `gen.scope.tuple` joins
chapter 7, `core.check.enter.tuple` joins chapter 13, and the rules listed
at the end of this chapter are revised. The rules use tuples of places
from RFC 0024 (`core.check.place-tuple`). W1 and W3 of
[with-blocks](../issues/with-blocks.md) are decided (the binder `with<k>`
and the built-in tuple scope); W2 is open.

r[ops.with]
`with HEAD as PAT { body }` enters a scope for `body`. `HEAD` is an
expression that names a place of a type that implements `Scope`; as for
`using` today, an expression of type `&S` or `&mut S` names the place it
refers to, of type `S`. The block

1. evaluates `HEAD` to its place;
2. holds the place shared for `body`, as `let _ = &e;` would
   ([values.alias](03-values-and-places.md));
3. calls `enter` on it, binds `PAT` to the value `enter` returns, and
   brings the key and the permission `enter` gives into scope;
4. calls `exit` on the place at the end of `body` and before every
   `return`, `break`, `continue` and `?` that leaves it, after the locals
   declared in `body` have been dropped, and then releases the hold.

`as PAT` may be left out, and then nothing is bound. The block has the
value of `body`. A struct literal or struct pattern directly before the
`{` of the body is parenthesized, as in the head of an `if`. A `with` has
a body: there is no statement form, and `with e as x;` is a syntax error.
`using` is not a statement.

r[ops.with.as]
In `HEAD`, an `as` that is not inside parentheses, brackets or braces
begins `PAT`; it is never a cast. A cast in the head is parenthesized:
`with (x as T) ..`.

r[ops.with.head]
A parenthesized list of two or more expressions as `HEAD` is a tuple of
places (`core.check.place-tuple`): each component is evaluated, left to
right, to its place, the components must be apart, and the tuple of them
is held shared, never moved. Its type is the tuple of the components'
types, which must each implement `Scope`; the tuple is then a scope under
`gen.scope.tuple`. Only the outer parentheses make a tuple of places: a
parenthesized list inside a component is an ordinary tuple value. `PAT`
is matched against the tuple of the values the components' `enter`
returns, with `_` binding nothing for its component. A pattern of another
arity is rejected. `with () ..` and `with (e,) ..` are not tuple heads;
`()` and a one-tuple are not scopes.

r[ops.with.key]
`with<K> HEAD ..` matches the irrefutable pattern of logical variables `K`
against the key: `with<k>` for one scope, `with<(j, k)>` for a pair. `K`
has the shape of the head's `Key` type and writes no types or bounds. The
key is a logical variable local to the block: no value whose type mentions
it outlives the block, whether by being returned, assigned or pushed to an
outer place, or captured by a closure that outlives it. Without `<K>` the
key has no name in the source.

r[ops.with.only]
`enter` and `exit` of `Scope` are called only by `with`. A program cannot
call them, as it cannot call a destructor.

r[ops.with.token]
The permission `enter` gives is an ordinary permission in the block's
context and may be lent to calls. Every inserted `exit` consumes it. A
block in which it, or for a tuple scope any component of it, has been
moved away or consumed at any exit is rejected.

r[ops.with.order]
Scopes are exited and locals are dropped in the reverse of the order in
which they were entered and declared. The components of a tuple scope are
entered left to right, all after the whole tuple is held, and exited
right to left, before the hold is released.

r[gen.scope.tuple]
A tuple `(A1, .., An)`, `n` two or more, each of whose components
implements `Scope`, implements `Scope`; the compiler provides the
implementation, at any depth of nesting. Its `Key` is
`(A1::Key, .., An::Key)`; its `Inside<k>` is
`(A1::Inside<k.0>, .., An::Inside<k.(n-1)>)`; its `Token<k>` is the tuple of
the components' tokens at those keys, a tuple of permissions under
`perm.tuple`. Its `enter` enters each component in order and gives every
token; its `exit` exits each in reverse order with its own token. A
program does not declare this implementation and cannot declare another.
It may be used wherever a `Scope` bound is required, including by a
generic function whose body enters a scope of its type parameter.

r[core.check.enter.tuple]
The implementation of `gen.scope.tuple` is built in: its `enter` and
`exit` have no core body. `enter v := f(&x) -> (ys)` with `f` its `enter`
is checked as the `enter` of each component of `x`, in order, on the
component places of the hold `x`; `v` is the tuple of their results and
`ys` the tuple of their keys and the tuple of their tokens. Its `exit` is
checked as each component's `exit`, in reverse order, with the component
of the token. A tuple token is pinned to `x` as one token
(`core.check.enter.token`). When types are known, elaboration may emit the
components' enters and exits directly, which this rule makes equivalent.

## Revised rules

- `ops.using`, `ops.using.block`, `ops.using.only`, `ops.using.key`,
  `ops.using.token`, `ops.using.pattern`, `ops.using.order`: replaced by
  the `ops.with` rules above.
- `perm.tuple`: add "A tuple of permissions that a tuple scope's `enter`
  gives is given and consumed whole, by the scope's `exit`
  (`core.check.enter.tuple`); any other tuple of permissions is needed
  shared only."
- `core.check.enter`: "the trait `Scope` ([ops.with](32-proposed-with-blocks.md))";
  a built-in implementation is checked by `core.check.enter.tuple`.
- `ops.for.lend`: "`for x in &p { body }` means
  `with p.lend() as r { for x in r.iter() { body } }`, and
  `for x in &mut p { body }` means
  `with p.lend_mut() as r { for x in r.iter_mut() { body } }`". Source
  programs do not change.
- `life.lend`: "A lifetime is also introduced by `with`"; its example and
  that of `life.lend.several` spelled with `with`.
- `elab.hold`: "An alias is a hold from the statement that binds it to the
  end of the enclosing block, and a `with` from its head to the end of its
  body"; the rest unchanged, with `with` for `using`.
- `elab.table`'s row for `using name = e;` becomes the row for
  `with HEAD as PAT { body }`, with the same lowering; a tuple scope of
  known type may lower to its components' enters in order and exits in
  reverse.
- Chapter 10's lookup convention `with(&key, |v| ..)` is renamed
  `get_with(&key, |v| ..)`, as `with` is a keyword (W2).
