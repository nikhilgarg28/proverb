# RFC 0030: `using` blocks

- **Status:** accepted
- **Issue:** issues/using-blocks.md
- **Supersedes:** none
- **Depends on:** RFC 0024 (tuples of places, `core.check.place-tuple`)

## Summary

A `using` scope always has a body, and several scopes are one tuple head:

```proverb
using n.lend_mut() as r { bump(r); }                 // one scope
using (xs.lend(), ys.lend()) as (a, b) { .. }        // two, entered in order
using (m.lock(), n.lock()) { .. }                    // nothing bound
using (xs.lend(), ys.lend()) as (a, _) { .. }        // one bound
using<k> set.lend() as r { touch<k>(); }             // the key named
```

The statement form `using x = e;`, which lasts to the end of the
enclosing block, is removed. A tuple whose components all implement
`Scope` implements `Scope` itself, structurally and at any arity: it enters
its components left to right and exits them right to left. So a
parenthesized head is one tuple of places with one meaning, whether read
as one scope or as several. The key of a scope is named by a binder before
the head, `using<k>`, so that `as (x, y)` always matches what `enter`
yields.

Accepting it authorizes the proposed rules of
[chapter 32](../../spec/32-proposed-using-blocks.md), the revisions of the
`ops.using` rules and the others listed there, and the migration of every
`using` statement in the specification, the standard library and the
litmus examples in the build PR, under the `expectation-change` label:
16 single-source examples that write a `using` statement, one more
(`litmus/ops-using/using-enter-called.reject`) whose expected message
names `using`, and the package cases `try-blocks/inner-using-cleanup` and
`try-blocks/outer-using-remains`. The last depends on the statement form:
its assignment `n = 2u32` moves inside the body, so its expected error
changes. Prose mentions in spec chapters 4, 6, 14, 18 and 19, std's
README (`using mut r = ..`, never specified) and design/compiler.md are
rewritten in the block form. The proof keyword `using` (`rewrite .. using
p`, and `pack p using (..)` and `select p as V using t` in the core) is
unchanged: it never begins an expression, so the two uses do not meet.

The owner decided the form on 2026-12-09: a body always, the tuple head, and a structural `Scope` for tuples, with a tuple of
permissions a permission. Nothing has run.

## Motivation

A scope's exit consumes a permission (`ops.using.token`). With the
statement form, where that happens is the end of whatever block the
statement sits in, which a reader must find. Requiring a body puts the
exit at a closing brace the reader can see. The cost is nesting, which a
head with several scopes removes. `using e as x { .. }` reads as C#'s
`using` block and Python's `with`, whose meaning it shares.

A head of several scopes was already specified
(`using (a, b) = (e1, e2)`, `ops.using.pattern`) and planned as
`using expr [as pattern]` in the compiler foundations task. Two readings
of `using (a, b)` — enter the tuple, or enter each — are made one by giving
tuples a `Scope` that enters each.

## Design

### The form

```text
using [<K>] HEAD [as PAT] { BODY }
```

- `HEAD` is an expression that names a place of a type that implements
  `Scope` (as `ops.using` requires today; `set.lend()` has type
  `&Lending<Set<T>>` and names the `Lending` it refers to), or a
  parenthesized list of two or more such expressions. A parenthesized
  list in this position is a tuple of places (RFC 0024): each component
  is evaluated left to right to a place, the components must be apart,
  and the tuple is held, one pointer per component, never moved into a
  temporary. Its type is the tuple of the components' types. Only the
  outer parentheses do this; `using ((a, b), c)` has an ordinary tuple
  value as its first component, which is not a place of a scope. `()`
  and a one-tuple are not heads.
- An `as` at the top level of `HEAD` begins the pattern and is never a
  cast (`ops.using.as`); a cast in the head is parenthesized. This is the
  rule that makes `using n.lend() as r {` parse; today `as` is a binary
  cast operator.
- `PAT` is an irrefutable pattern matched against the value `enter`
  yields; `_` binds nothing. Without `as`, nothing is bound.
- `K` is an irrefutable pattern of logical variables matched against the
  key: `using<k>` for one scope, `using<(j, k)>` for a tuple. It has the
  shape of the key and writes no types or bounds. Without it the key has
  no name in the source, as today.
- The block has the value of `BODY`. A struct literal or struct pattern
  directly before the `{` of the body is parenthesized, as in the head of
  an `if`.

The meaning is today's `using name = e { body }`: evaluate the head and
hold its places (all of them, for a tuple head); call `enter` on it, bind the key, the pattern and the permission `enter`
gives; hold the head's places shared for the body; call `exit` at the end
of the body and before every `return`, `break`, `continue` and `?` that
leaves it. The key, token and only-called-by-`using` rules carry over, the key
named by the new binder.

There is no statement form: `using e as x;` is a syntax error that says a
`using` needs a body. The statement `using x = e;` is an error that
suggests the block it becomes.

### Tuples are scopes

A tuple `(A1, .., An)`, `n >= 2`, whose every component implements
`Scope`, implements `Scope`. The compiler provides the implementation, as
it provides a tuple's classes from its components'; no declaration in std
can, because there are no variadic generics and `enter` and `exit` are
called only by `using`.

| Member | For `(A, B)` |
|---|---|
| `Key` | `(A::Key, B::Key)` |
| `Inside<k>` | `(A::Inside<k.0>, B::Inside<k.1>)` |
| `Token<k>` | `(A::Token<k.0>, B::Token<k.1>)`, a tuple of permissions (`perm.tuple`) |
| `enter` | enters `A`, then `B`; the key and value are the pairs of theirs, and it gives both tokens |
| `exit` | exits `B` with its token, then `A` with its own |

Longer tuples are the same, component by component, and a component of
a tuple type that is itself a tuple of scopes is a scope by the same
rule. A generic function bounded by `S: Scope` may be given a tuple of
scopes.

The implementation cannot be an ordinary core declaration: its `enter`
would have to enter each component and return their tokens, and the core
pins a token to the hold it entered and never returns it
(`core.check.enter.token`). Nor can elaboration always expand it: a
generic body `using s { .. }` for `s: &S`, `S: Scope`, is checked once with
`S` abstract. So the implementation is built in, and the core checks an
`enter` of it as the `enter` of each component, in order, on the
component places, and its `exit` as each component's `exit` in reverse
(`core.check.enter.tuple`). Where types are known, elaboration may emit
the component calls directly; the rule makes the two equivalent. This is
one new core rule, with a Lean relation and a lemma that the composed
contract is what the component enters give. W3 asks whether to take it or
to keep tuples out of generic `Scope` bounds.

`using t as (x, y) { .. }` for a variable `t` of tuple type therefore
enters each of its components, as `using (a, b)` does.

### Naming the key

Today the key is named by a pair pattern, `using (k, name) = e`. With
tuple scopes that is ambiguous: `as (x, y)` could be a key and a value, or
the two values of a pair. The key moves to a binder before the head,
written as generic parameters are, since a key is a logical variable
local to the block:

```proverb
using<k> set.lend() as r { touch<k>(); }
using<(j, k)> (xs.lend(), ys.lend()) as (a, b) { both<j, k>(a, b); }
```

### `using` stays the keyword

`using` is already reserved; it stays so. `with` is not made a keyword,
so it stays free as an ordinary name: chapter 10's lookup convention
`with(&key, |v| ..)` and a method such as `KEY.with(..)` are unaffected.
An earlier draft renamed the block `with`; the owner kept `using` (W2).

### Lending several places

`life.lend.several` lends one tuple, `(&xs, &ys).lend()`, under one
lifetime. `(xs.lend(), ys.lend())` is two scopes with two lifetimes, so
`using<(j, k)>` names two keys. Both stay; the first is one scope whose
inside is a pair of references.

### What changes elsewhere

- `ops.for.lend`: `for x in &p { body }` means
  `using p.lend() as r { for x in r.iter() { body } }`, and likewise for
  `&mut p`.
- `perm.tuple`: a tuple scope's token is given and consumed whole; any
  other tuple of permissions is still needed shared only.
- `life.lend`, `life.lend.several`, `fn.*` examples, chapter 14's table
  row and `elab.hold`'s text, and chapter 13's mention of `using` in
  `core.check.enter`: the same meaning, in the block form.

## Rules

| Rule | Examples |
|---|---|
| `ops.using` | `litmus-packages/ops-using/one-scope.accept.json`, `litmus-packages/ops-using/block-value.accept.json`, `litmus-packages/ops-using/early-return.accept.json`, `litmus-packages/ops-using/loop-break.accept.json`, `litmus-packages/ops-using/no-body.reject.json`, `litmus-packages/ops-using/using-statement.reject.json`, `litmus-packages/ops-using/place-held.reject.json` |
| `ops.using.as` | `litmus-packages/ops-using/one-scope.accept.json`, `litmus-packages/ops-using/cast-parenthesized.accept.json`, `litmus-packages/ops-using/cast-in-head.reject.json` |
| `ops.using.head` | `litmus-packages/ops-using/two-scopes.accept.json`, `litmus-packages/ops-using/no-binding.accept.json`, `litmus-packages/ops-using/skip-binding.accept.json`, `litmus-packages/ops-using/pattern-arity.reject.json`, `litmus-packages/ops-using/overlapping-head.reject.json`, `litmus-packages/ops-using/nested-head.reject.json`, `litmus-packages/ops-using/tuple-with-non-scope.reject.json` |
| `ops.using.key` | `litmus-packages/ops-using/key-named.accept.json`, `litmus-packages/ops-using/tuple-keys-named.accept.json`, `litmus-packages/ops-using/key-escapes.reject.json`, `litmus-packages/ops-using/key-shape.reject.json` |
| `ops.using.only` | `litmus-packages/ops-using/helper-borrows-token.accept.json`, `litmus-packages/ops-using/enter-called.reject.json` |
| `ops.using.token` | `litmus-packages/ops-using/helper-borrows-token.accept.json`, `litmus-packages/ops-using/token-ended.reject.json`, `litmus-packages/ops-using/component-token-ended.reject.json` |
| `ops.using.order` | `litmus-packages/ops-using/two-scopes.accept.json`, `litmus-packages/ops-using/exit-order.accept.json` |
| `gen.scope.tuple` | `litmus-packages/ops-using/tuple-variable.accept.json`, `litmus-packages/ops-using/generic-scope-tuple.accept.json`, `litmus-packages/ops-using/unit-head.reject.json` |
| `core.check.enter.tuple` | `litmus-packages/ops-using/generic-scope-tuple.accept.json`, `litmus-packages/ops-using/component-token-ended.reject.json` |

`ops.using.order` has no reject example: the exits are inserted, so a
source program cannot write them out of order; `exit-order.accept` is an
example whose result depends on the order. The revised `ops.for.lend`
and `life.lend` keep their examples, whose source does not change.
`no-body.reject` and `using-statement.reject` are parser errors once the
grammar lands; the build PR marks them `"stage": "syntax"`.
`ops.using.block` and `ops.using.pattern` are removed; their examples in
`litmus/ops-using/` move to the block form with the rest of the
migration.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Tuples of scopes implement `Scope`, built in, at every arity of two or more |
| Contracts, logic and proofs | A tuple scope's key is a tuple of keys; its token a tuple of permissions, given and consumed whole (`perm.tuple` revised). Facts are those of the components' contracts |
| Ownership and permissions | The head's places are held shared for the body, as `ops.using` says today; a tuple head holds every component, which must be apart, before entering any |
| Erasure and runtime behavior | Unchanged: the same enters and exits, now always at a visible closing brace |
| Modules, compilation and caching | None: `using` is already a keyword, and `with` stays a name |
| C interoperability | None |
| Diagnostics | A `using` statement or a `using` without a body gets an error suggesting the block form |
| Trust model and Lean model | No new trust. One new core rule, `core.check.enter.tuple`, with its Lean relation and a lemma that it agrees with entering the components one by one |

## Alternatives

**Keep the statement form beside the block.** Fewer braces, but the exit
point is wherever the enclosing block ends. The owner chose a body always.

**A comma list, Python's form** (`using a as x, b as y { .. }`). No tuple
ambiguity to resolve, but the owner preferred the tuple look, and the
structural `Scope` makes the tuple unambiguous.

**A parenthesized group that is not a tuple value.** Resolves the
ambiguity by a parsing rule only; a tuple of scopes held in a variable or
passed to generic code would not be a scope. The structural
implementation covers both.

**Keep naming the key by a pair pattern.** Ambiguous once a tuple yields a
pair; see above.

**Rename the block `with`.** Reads as Python, but reserving `with`
takes a common method name (`map.with(..)`, `KEY.with(..)`), and a
contextual `with` at the start of an expression is ambiguous with a call
`with(a, b)`. The owner kept `using` (W2).

## Prior art

- Python's `using a as x, b as y:` (2.7) and its parenthesized form
  (3.10); exits run in reverse order of entry.
- C#'s `using` statement and declaration (the declaration form lasts to the
  end of the enclosing scope, which this RFC removes).
- Rust has no scope statement; guards drop at the end of the enclosing
  block, the form this RFC moves away from.

## Unresolved questions

All decided, in [using-blocks](../../issues/using-blocks.md): W1, the key
binder `using<k>`; W2, the keyword `using` kept and reserved, `with` left
free; W3, a built-in core rule for tuple scopes so that generic code may be
given them.

Implementation, after acceptance, in one vertical slice: parser
(the block form, the binder, the tuple head, errors for the `using`
statement and a missing body); typing (the structural `Scope` for tuples); the core rule and its Lean
relation; elaboration (the existing `using` lowering, with a tuple scope
of known type expanded to its components);
the migration of every `using` statement.
