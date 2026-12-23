# `using` blocks

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0030 on 2026-12-09, recorded on PR #134
- **Blocks:** RFC 0030; the compiler foundations task's generic scope work
- **Rules:** `ops.using`, `ops.using.as`, `ops.using.head`, `ops.using.key`, `ops.using.only`, `ops.using.deed`, `ops.using.order`, `gen.scope.tuple`, `core.check.enter.tuple`, `perm.tuple`, `ops.for.lend`, `life.lend`, `elab.table`

## Question

The owner decided (2026-12-09) that a scope always has a body, that
several scopes are written as a tuple head
(`using (a, b) as (x, y) { .. }`), and that a tuple of scopes is a
scope, with a tuple of permissions a permission.
[RFC 0030](../design/rfcs/0030-using-blocks.md) is the proposal. Three
choices were put to the owner; all are decided.

| # | Question | Options | Recommended |
|---|---|---|---|
| W1 | How is the key named, now that `as (x, y)` matches a tuple scope's values? | (a) A binder before the head: `using<k> e as x`, `using<(j, k)> (a, b) as (x, y)`. (b) A clause after the pattern: `using e as x key k`. (c) Keep the pair pattern for one scope only (`as (k, x)`), and no way to name the keys of a tuple scope | (a): a key is a logical variable local to the block, and logical variables are introduced in angle brackets elsewhere |
| W2 | Which keyword names the block? | (a) `with`, reserved, with chapter 10's lookup convention `with(&key, \|v\| ..)` renamed `get_with`. (b) `with`, contextual. (c) Keep `using`, already reserved, and leave `with` free as a name | (a) was recommended; the owner chose (c) |
| W3 | How does a tuple of scopes reach generic code (`fn f<S: Scope>(s: &S) { using s { .. } }`), where elaboration cannot expand it? | (a) A built-in implementation, with one core rule checking its `enter` and `exit` as the components' in order (`core.check.enter.tuple`), a Lean relation and a lemma. (b) Tuples are scopes only in a `using` head of known type; they do not satisfy a `Scope` bound | (a): a tuple of scopes is then a scope everywhere, as decided, at the cost of one core rule that composes existing ones |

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

The owner took W1 (a), the key binder before the head, and W3
(a), a built-in tuple `Scope` checked by `core.check.enter.tuple`. W2 is
open: the owner asked for its reasons.

### 2026-12-09, W2 decided

The owner chose to keep the keyword `using` for the block, reserved as it
is today, and to leave `with` free as an ordinary name (option (c)). The
RFC, chapter 32 and the examples are respelled `using`; the files are
renamed from `with-blocks` to `using-blocks`. The `ops.using` rules are
now revised rather than replaced, and `ops.using.block` and
`ops.using.pattern` are removed.

### 2026-12-09, accepted

The owner accepted RFC 0030 (2026-12-09, 05:27 UTC) with W1 (a), W2 (c)
and W3 (a) as decided above.

### 2026-12-13, rules moved into the chapters

Chapter 32's rules joined chapters 6, 7, 8, 13 and 14 ahead of the build.
`ops.using.block` and `ops.using.pattern` are removed, so they leave this
issue's rule list.
