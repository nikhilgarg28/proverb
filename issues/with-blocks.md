# `with` blocks

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0030; the compiler foundations task's generic scope work
- **Rules:** `ops.with`, `ops.with.head`, `ops.with.key`, `ops.with.only`, `ops.with.token`, `ops.with.order`, `ops.with.as`, `gen.scope.tuple`, `core.check.enter.tuple`, `perm.tuple`, `ops.using`, `ops.for.lend`, `life.lend`, `elab.table`

## Question

The owner decided (2026-12-09) that a scope always has a body, that
`using` is renamed `with`, that several scopes are written as a tuple
head (`with (a, b) as (x, y) { .. }`), and that a tuple of scopes is a
scope, with a tuple of permissions a permission.
[RFC 0030](../design/rfcs/0030-with-blocks.md) is the proposal. Three
choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| W1 | How is the key named, now that `as (x, y)` matches a tuple scope's values? | (a) A binder before the head: `with<k> e as x`, `with<(j, k)> (a, b) as (x, y)`. (b) A clause after the pattern: `with e as x key k`. (c) Keep the pair pattern for one scope only (`as (k, x)`), and no way to name the keys of a tuple scope | (a): a key is a logical variable local to the block, and logical variables are introduced in angle brackets elsewhere |
| W2 | `with` becomes a keyword; what of the lookup convention `with(&key, \|v\| ..)` in chapter 10? | (a) Reserve `with` everywhere and rename the convention `get_with`. (b) Make `with` contextual, so a method may still be called `with` | (a): no std declaration has the name today, and a contextual keyword at the start of an expression is ambiguous with a call `with(a, b)` |
| W3 | How does a tuple of scopes reach generic code (`fn f<S: Scope>(s: &S) { with s { .. } }`), where elaboration cannot expand it? | (a) A built-in implementation, with one core rule checking its `enter` and `exit` as the components' in order (`core.check.enter.tuple`), a Lean relation and a lemma. (b) Tuples are scopes only in a `with` head of known type; they do not satisfy a `Scope` bound | (a): a tuple of scopes is then a scope everywhere, as decided, at the cost of one core rule that composes existing ones |

## Log

### 2026-12-09, RFC 0030

The owner asked to require a body, rename to `with`, and use the tuple
form, then proposed a structural `Scope` for tuples to remove the
tuple-or-list ambiguity, and agreed that a tuple of permissions is a
permission. RFC 0030 drafted; W1 and W2 raised.

### 2026-12-09, RFC 0030 review

A fresh review found that the tuple implementation cannot be an ordinary
core declaration (a token is pinned to its hold and never returned) and
that generic bodies cannot be expanded; W3 raised. Also fixed: `as` in the
head versus the cast operator, the tuple token versus `perm.tuple`, the
`lend()` result being a reference, nested heads, hold-then-enter order,
and the migration list.

### 2026-12-09, W1 and W3 decided

The owner took W1 (a), the key binder `with<k>` before the head, and W3
(a), a built-in tuple `Scope` checked by `core.check.enter.tuple`. W2 is
open: the owner asked for its reasons.
