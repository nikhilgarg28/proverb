# 32. Proposed: `using` blocks (RFC 0030)

**Every rule in this chapter is from
[RFC 0030](../design/rfcs/0030-using-blocks.md), which the owner accepted
on 2026-12-09. None is implemented yet.** When it is built, `ops.using.as` and
`ops.using.head` join chapter 6 under "Scopes", `gen.scope.tuple` joins
chapter 7, `core.check.enter.tuple` joins chapter 13, and the rules listed
at the end of this chapter are revised or removed. The rules use tuples of
places from RFC 0024 (`core.check.place-tuple`). W1, W2 and W3 of
[using-blocks](../issues/using-blocks.md) are decided: the binder
`using<k>`, the keyword `using` kept and reserved with `with` left free,
and the built-in tuple scope.

`using` is a reserved keyword, as it is today; `with` is not a keyword
and stays free for names such as a method `with`.

r[ops.using.as]
In the head of a `using` block, an `as` that is not inside parentheses,
brackets or braces begins the pattern; it is never a cast. A cast in the
head is parenthesized: `using (x as T) ..`.

r[ops.using.head]
A parenthesized list of two or more expressions as the head of a `using`
block is a tuple of places (`core.check.place-tuple`): each component is
evaluated, left to right, to its place, the components must be apart, and
the tuple of them is held shared, never moved. Its type is the tuple of
the components' types, which must each implement `Scope`; the tuple is
then a scope under `gen.scope.tuple`. Only the outer parentheses make a
tuple of places: a parenthesized list inside a component is an ordinary
tuple value. The pattern is matched against the tuple of the values the
components' `enter` returns, with `_` binding nothing for its component. A
pattern of another arity is rejected. `using () ..` and `using (e,) ..` are
not tuple heads; `()` and a one-tuple are not scopes.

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

`ops.using` becomes:

> `using [<K>] HEAD [as PAT] { body }` enters a scope for `body`. `HEAD`
> is an expression that names a place of a type that implements `Scope`;
> an expression of type `&S` or `&mut S` names the place it refers to, of
> type `S`. The block
>
> 1. evaluates `HEAD` to its place;
> 2. holds the place shared for `body`, as `let _ = &e;` would
>    ([values.alias](03-values-and-places.md));
> 3. calls `enter` on it, binds `PAT` to the value `enter` returns, and
>    brings the key and the permission `enter` gives into scope;
> 4. calls `exit` on the place at the end of `body` and before every
>    `return`, `break`, `continue` and `?` that leaves it, after the locals
>    declared in `body` have been dropped, and then releases the hold.
>
> `as PAT` may be left out, and then nothing is bound. The block has the
> value of `body`. A struct literal or struct pattern directly before the
> `{` of the body is parenthesized, as in the head of an `if`. A `using`
> has a body: there is no statement form, and `using e as x;` and
> `using x = e;` are syntax errors.

`ops.using.key` becomes:

> `using<K> HEAD ..` matches the irrefutable pattern of logical variables
> `K` against the key: `using<k>` for one scope, `using<(j, k)>` for a
> pair. `K` has the shape of the head's `Key` type and writes no types or
> bounds. The key is a logical variable local to the block: no value whose
> type mentions it outlives the block, whether by being returned, assigned
> or pushed to an outer place, or captured by a closure that outlives it.
> Without `<K>` the key has no name in the source.

`ops.using.only` is unchanged: `enter` and `exit` of `Scope` are called
only by `using`.

`ops.using.token` becomes:

> The permission `enter` gives is an ordinary permission in the block's
> context and may be lent to calls. Every inserted `exit` consumes it. A
> block in which it, or for a tuple scope any component of it, has been
> moved away or consumed at any exit is rejected.

`ops.using.order` becomes:

> Scopes are exited and locals are dropped in the reverse of the order in
> which they were entered and declared. The components of a tuple scope
> are entered left to right, all after the whole tuple is held, and exited
> right to left, before the hold is released.

`ops.using.block` and `ops.using.pattern` are removed: every `using` has a
body (`ops.using`), and several scopes are a tuple head
(`ops.using.head`).

Other rules:

- `perm.tuple`: add "A tuple of permissions that a tuple scope's `enter`
  gives is given and consumed whole, by the scope's `exit`
  (`core.check.enter.tuple`); any other tuple of permissions is needed
  shared only."
- `core.check.enter`: a built-in implementation of `Scope` is checked by
  `core.check.enter.tuple`.
- `ops.for.lend`: "`for x in &p { body }` means
  `using p.lend() as r { for x in r.iter() { body } }`, and
  `for x in &mut p { body }` means
  `using p.lend_mut() as r { for x in r.iter_mut() { body } }`". Source
  programs do not change.
- `life.lend` and `life.lend.several`: their examples spelled with the
  block form.
- `elab.hold`: "An alias is a hold from the statement that binds it to the
  end of the enclosing block, and a `using` from its head to the end of
  its body"; the rest unchanged.
- `elab.table`'s row for `using name = e;` becomes the row for
  `using HEAD as PAT { body }`, with the same lowering; a tuple scope of
  known type may lower to its components' enters in order and exits in
  reverse.
