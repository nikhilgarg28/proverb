# Proposed generic scopes (RFC 0015)

[RFC 0015](../design/rfcs/0015-generic-scopes.md) proposes this chapter.
The revisions to existing rules take effect on acceptance of that RFC.

r[ops.using.binding]
`using e as p;` evaluates the scope place `e`, enters it, and binds the
scope's result to `p` for the enclosing block. `using e;` omits the
binding and discards the result under the ordinary wildcard rules. A
whole-value binding may be marked `mut`. For a single scope, the
existing key-and-inside pattern uses `as (k, p)`. An outer `as` in the
using head starts the binding. Parenthesize a cast in the head.

`using e as p { body }` and `using e { body }` limit the scope to the
body. The body computes its result before cleanup. A struct literal at
the head is parenthesized as for `if`. A local key cannot appear in an
escaping value or in the type of a variable outside the scope.

r[ops.using.group]
The top-level tuple form `using (e1, e2, ...) as (p1, p2, ...);` evaluates
and enters each operand from left to right as a distinct scope. The
bindings become visible after the group has entered. Each operand
supplies its own hold, key and token. On a control transfer leaving the
group, cleanup visits the entered scopes in reverse order, including when
an operand is still being evaluated. The inside results of earlier
operands are already live and must be cleaned up in the same order as
ordinary locals, before their respective exits, even if their bindings
are not yet visible. A group with no binding applies the ordinary
wildcard rules to each inside result. To group the components of
an existing tuple, write their places, as in `using (pair.0, pair.1);`.
This form adds no tuple implementation of `Scope`.

r[ops.using.needs]
The selected implementation declares shared `Needs` and exclusive
`NeedsMut` types. Both hooks borrow those types for the duration of the
call. Each call uses the ordinary contract rules, including deterministic
lookup of eligible fungible permissions and unit argument synthesis. A
nonempty mutable tuple is one borrow of a whole tuple place of the exact
type. The generated exit reserves its held receiver and the exact pinned
token before it looks up either omitted permission in the current path's
state. This applies when a requirement has the same type as the token and
when the pinned token has type `()`. Two omitted unit borrows use distinct
fresh places for each call. An abstract associated type is an ordinary
requirement until it is known to equal `()`. Authority borrowed by entry
is available to the body between hooks.

```proverb
trait Scope {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    type Key: Logical;
    type Inside<k: Key>;
    type Token<k: Key>: ?Discard + Fungible;

    fn enter(&self) -> (k: Key, x: Inside<k>)
        needs(&Needs, &mut NeedsMut) gives(Token<k>);
    fn exit<k: Key>(&self) needs(&Needs, &mut NeedsMut, Token<k>);
}
```

r[ops.using.storage]
A scope holds its descriptor place for the whole body. Hook authority can
permit changes through an ordinary exclusive permission for a separate
referent. It does not permit replacing the held descriptor. The
implementation exposes any required storage identity in its declared types
or contracts. An associated permission type uses the declaration's
parameters, without capturing the value of a runtime local or `self`.
An erased permission carries no runtime observation.

The proposed protocol will use an explicit shared or exclusive associated
receiver mode. Its spelling and checking rules are tracked in the
[borrow-mode design](../issues/scope-hook-receiver-mode.md). A shared
alias alone cannot establish the exclusive hold required by mutable
lending.

## Revisions to existing rules

| Existing rule | Proposed revision |
|---|---|
| `ops.using`, `ops.using.block`, `ops.using.pattern` | Use `ops.using.binding` and `ops.using.group` for the new head and the existing lexical cleanup. Both forms select the declared scope hooks. |
| `ops.using.key` | A single scope names its key with `using e as (k, p)`. Each grouped operand has its own key. |
| `ops.using.token`, `ops.using.order` | Keep the existing pinning and reverse cleanup rules. A non-unwinding abort remains non-unwinding. |
| `core.check.enter`, `core.check.enter.token` | The checker resolves `enter` and `exit` through the same checked `Scope` application. The entry and inserted exit carry ordinary checked permission arguments as well as the selected declaration, hold, and indices. Entry pins its returned token to this hold. Binding a key introduces no proof that its value differs from another entry's key. Lifetime lending still requires the fresh key promised by `New`. Exit explicitly consumes the exact pinned token before release, and checks its other arguments through the ordinary call rule. Calls outside the scope protocol cannot invoke either hook. |
| `elab.hold`, `elab.table` | Elaborate each hook with its own evaluated permission borrows, preserving their effects, exact declaration identity, and the cleanup order. Erase logical arguments using the normal erasure rules without removing effectful calls. |
| `life.lend` | Set both associated requirements to `()` on the standard lending descriptors. Select `Lend` and `LendMut` by declaration identity and use the general scope protocol. Keep an exclusive parent hold when lending mutably and check restoration at release. Mutating the yielded reference uses `using place.lend_mut() as mut r`. |
