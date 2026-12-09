# 32. Proposed: `with` blocks (RFC 0030)

**Every rule in this chapter is proposed by
[RFC 0030](../design/rfcs/0030-with-blocks.md). None is accepted and none
is implemented.** If the RFC is accepted, the `ops.with` rules replace the
`ops.using` rules of chapter 6 under "Scopes", `gen.scope.tuple` joins
chapter 7, and the rules listed at the end of this chapter are revised.
W1 and W2 of [with-blocks](../issues/with-blocks.md) are open.

r[ops.with]
`with HEAD as PAT { body }` enters a scope for `body`. `HEAD` is an
expression whose result is a place of a type that implements `Scope`. The
block

1. evaluates `HEAD`;
2. calls `enter` on it, binds `PAT` to the value `enter` returns, and
   brings the key and the permission `enter` gives into scope;
3. holds the place shared for `body`, as `let _ = &e;` would
   ([values.alias](03-values-and-places.md));
4. calls `exit` on the place at the end of `body` and before every
   `return`, `break`, `continue` and `?` that leaves it.

`as PAT` may be left out, and then nothing is bound. The block has the
value of `body`. A struct literal directly before the `{` is
parenthesized, as in the head of an `if`. A `with` has a body: there is no
statement form, and `with e as x;` is a syntax error. `using` is not a
statement.

r[ops.with.head]
A parenthesized list of two or more expressions as `HEAD` is a tuple of
places (`core.check.place-tuple`): each is evaluated, left to right, to a
place, and the tuple of them is lent and held shared, never moved. Its type
is the tuple of their types, a scope under `gen.scope.tuple`. `PAT` is
then matched against the tuple of the values its components' `enter`
returns; `_` in it binds nothing for that component.

r[ops.with.key]
`with<K> HEAD ..` binds the irrefutable pattern of logical variables `K`
to the key: `with<k>` for one scope, `with<(j, k)>` for a pair of scopes.
The key is a logical variable local to the block. A type that mentions it
cannot be written outside the block, so no value of such a type is
returned from the block or assigned to a variable declared outside it.
Without `<K>` the key has no name in the source.

r[ops.with.only]
`enter` and `exit` of `Scope` are called only by `with`. A program cannot
call them, as it cannot call a destructor.

r[ops.with.token]
The permission `enter` gives is an ordinary permission in the block's
context. Every inserted `exit` consumes it. A block in which it has been
moved away or consumed at any exit is rejected.

r[ops.with.order]
Scopes are exited and locals are dropped in the reverse of the order in
which they were entered and declared. The components of a tuple scope are
entered left to right and exited right to left.

r[gen.scope.tuple]
A tuple `(A1, .., An)`, `n` two or more, each of whose components
implements `Scope`, implements `Scope`; the compiler provides the
implementation. Its `Key` is `(A1::Key, .., An::Key)`; its `Inside<k>` is
`(A1::Inside<k.0>, .., An::Inside<k.(n-1)>)`; its `Token<k>` is the tuple of
the components' tokens at those keys, a tuple of permissions under
`perm.tuple`. Its `enter` enters each component in order and gives every
token; its `exit` exits each in reverse order with its own token. A
program does not declare this implementation and cannot declare another.

## Revised rules

- `ops.using`, `ops.using.block`, `ops.using.only`, `ops.using.key`,
  `ops.using.token`, `ops.using.pattern`, `ops.using.order`: replaced by
  the `ops.with` rules above.
- `ops.for.lend`: "`for x in &p { body }` means
  `with p.lend() as r { for x in r.iter() { body } }`, and
  `for x in &mut p { body }` means
  `with p.lend_mut() as r { for x in r.iter_mut() { body } }`".
- `life.lend`: "A lifetime is also introduced by `with`"; its example and
  that of `life.lend.several` spelled with `with`.
- `elab.table`'s row for `using name = e;` becomes the row for
  `with HEAD as PAT { body }`, with the same lowering; a tuple scope
  lowers to its components' enters in order and exits in reverse.
- Chapter 10's lookup convention `with(&key, |v| ..)` is renamed
  `get_with(&key, |v| ..)`, as `with` is a keyword (W2).
