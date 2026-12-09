# RFC 0030: `with` blocks

- **Status:** draft
- **Issue:** issues/with-blocks.md
- **Supersedes:** none

## Summary

`using` becomes `with`, and a scope always has a body:

```proverb
with n.lend_mut() as r { bump(r); }                 // one scope
with (xs.lend(), ys.lend()) as (a, b) { .. }        // two, entered in order
with (m.lock(), n.lock()) { .. }                    // nothing bound
with (xs.lend(), ys.lend()) as (a, _) { .. }        // one bound
with<k> set.lend() as r { touch<k>(); }             // the key named
```

The statement form `using x = e;`, which lasts to the end of the
enclosing block, is removed. A tuple whose components all implement
`Scope` implements `Scope` itself, structurally and at any arity: it enters
its components left to right and exits them right to left. So a
parenthesized head is one tuple of places with one meaning, whether read
as one scope or as several. The key of a scope is named by a binder before
the head, `with<k>`, so that `as (x, y)` always matches what `enter`
yields.

Accepting it authorizes the proposed rules of
[chapter 32](../../spec/32-proposed-with-blocks.md), which replace the
`ops.using` rules, the revisions listed there, and the migration of every
`using` statement in the specification, the standard library and the
litmus examples in the build PR (17 single-source examples and the package
cases that use it), under the `expectation-change` label. The proof
keyword `using` (`rewrite .. using p`, and `pack p using (..)` in the
core) is unchanged.

The owner decided the form on 2026-12-09: a body always, the name `with`,
the tuple head, and a structural `Scope` for tuples, with a tuple of
permissions a permission. Nothing has run.

## Motivation

A scope's exit consumes a permission (`ops.using.token`). With the
statement form, where that happens is the end of whatever block the
statement sits in, which a reader must find. Requiring a body puts the
exit at a closing brace the reader can see. The cost is nesting, which a
head with several scopes removes. `with e as x` reads as Python's context
managers, whose meaning it shares.

A head of several scopes was already specified
(`using (a, b) = (e1, e2)`, `ops.using.pattern`) and planned as
`using expr [as pattern]` in the compiler foundations task. Two readings
of `with (a, b)` — enter the tuple, or enter each — are made one by giving
tuples a `Scope` that enters each.

## Design

### The form

```text
with [<K>] HEAD [as PAT] { BODY }
```

- `HEAD` is an expression whose result is a place of a type that
  implements `Scope` (as `ops.using` requires today), or a parenthesized
  list of two or more such expressions. A parenthesized list in this
  position is a tuple of places (RFC 0024): each component is evaluated
  left to right to a place, and the tuple is lent, one pointer per
  component, never moved into a temporary. Its type is the tuple of the
  components' types.
- `PAT` is an irrefutable pattern matched against the value `enter`
  yields; `_` binds nothing. Without `as`, nothing is bound.
- `K` is an irrefutable pattern of logical variables matched against the
  key: `with<k>` for one scope, `with<(j, k)>` for a tuple. Without it the
  key has no name in the source, as today.
- The block has the value of `BODY`. A struct literal directly before the
  `{` is parenthesized, as in the head of an `if`.

The meaning is today's `using name = e { body }`: evaluate the head;
call `enter` on it, bind the key, the pattern and the permission `enter`
gives; hold the head's places shared for the body; call `exit` at the end
of the body and before every `return`, `break`, `continue` and `?` that
leaves it. The key, token and only-called-by-`with` rules carry over with
`using` renamed.

There is no statement form: `with e as x;` is a syntax error that says a
`with` needs a body. A `using` statement is an error that suggests the
`with` it becomes.

### Tuples are scopes

A tuple `(A1, .., An)`, `n >= 2`, whose every component implements
`Scope`, implements `Scope`. The compiler provides the implementation, as
it provides a tuple's classes from its components'; no declaration in std
can, because there are no variadic generics and `enter` and `exit` are
called only by `with`.

| Member | For `(A, B)` |
|---|---|
| `Key` | `(A::Key, B::Key)` |
| `Inside<k>` | `(A::Inside<k.0>, B::Inside<k.1>)` |
| `Token<k>` | `(A::Token<k.0>, B::Token<k.1>)`, a tuple of permissions (`perm.tuple`) |
| `enter` | enters `A`, then `B`; the key and value are the pairs of theirs, and it gives both tokens |
| `exit` | exits `B` with its token, then `A` with its own |

Longer tuples are the same, component by component; a component that is
itself a tuple of scopes is entered by this rule. Because the
implementation is the same sequence of enters and exits that a list of
scopes would elaborate to, elaboration expands it so, and the core needs
nothing new: each component's `enter` and `exit` appear as they do for one
scope (`elab.table`, `core.check.enter`). A generic function bounded by
`S: Scope` may be given a tuple of scopes.

`with t as (x, y) { .. }` for a variable `t` of tuple type therefore
enters each of its components, as `with (a, b)` does.

### Naming the key

Today the key is named by a pair pattern, `using (k, name) = e`. With
tuple scopes that is ambiguous: `as (x, y)` could be a key and a value, or
the two values of a pair. The key moves to a binder before the head,
written as generic parameters are, since a key is a logical variable
local to the block:

```proverb
with<k> set.lend() as r { touch<k>(); }
with<(j, k)> (xs.lend(), ys.lend()) as (a, b) { both<j, k>(a, b); }
```

### `with` is a keyword

`with` is reserved. The standard library's convention table in chapter 10
lists a lookup method `with(&key, |v| ..)`; it is renamed `get_with`. No
standard library declaration has the name today.

### What changes elsewhere

- `ops.for.lend`: `for x in &p { body }` means
  `with p.lend() as r { for x in r.iter() { body } }`, and likewise for
  `&mut p`.
- `life.lend`, `life.lend.several`, `fn.*` examples, chapter 14's table
  row and `elab.hold`'s text, and chapter 13's mention of `using`: the
  same meaning, spelled `with`.

## Rules

| Rule | Examples |
|---|---|
| `ops.with` | `litmus-packages/ops-with/one-scope.accept.json`, `litmus-packages/ops-with/block-value.accept.json`, `litmus-packages/ops-with/no-body.reject.json`, `litmus-packages/ops-with/using-statement.reject.json`, `litmus-packages/ops-with/place-held.reject.json` |
| `ops.with.head` | `litmus-packages/ops-with/two-scopes.accept.json`, `litmus-packages/ops-with/no-binding.accept.json`, `litmus-packages/ops-with/skip-binding.accept.json`, `litmus-packages/ops-with/pattern-arity.reject.json` |
| `ops.with.key` | `litmus-packages/ops-with/key-named.accept.json`, `litmus-packages/ops-with/tuple-keys-named.accept.json`, `litmus-packages/ops-with/key-escapes.reject.json` |
| `ops.with.only` | `litmus-packages/ops-with/key-named.accept.json`, `litmus-packages/ops-with/enter-called.reject.json` |
| `ops.with.token` | `litmus-packages/ops-with/one-scope.accept.json`, `litmus-packages/ops-with/token-ended.reject.json` |
| `ops.with.order` | `litmus-packages/ops-with/two-scopes.accept.json`, `litmus-packages/ops-with/token-ended.reject.json` |
| `gen.scope.tuple` | `litmus-packages/ops-with/tuple-variable.accept.json`, `litmus-packages/ops-with/generic-scope-tuple.accept.json`, `litmus-packages/ops-with/tuple-with-non-scope.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Tuples of scopes implement `Scope`, provided by the compiler at every arity of two or more |
| Contracts, logic and proofs | A tuple scope's key is a tuple of keys; its token a tuple of permissions under `perm.tuple`. Facts are those of the components' contracts |
| Ownership and permissions | The head's places are held shared for the body, as `ops.using` says today; a tuple head holds each component |
| Erasure and runtime behavior | Unchanged: the same enters and exits, now always at a visible closing brace |
| Modules, compilation and caching | `with` becomes a keyword |
| C interoperability | None |
| Diagnostics | `using` and a `with` without a body get errors suggesting the new form |
| Trust model and Lean model | None new: the core's `enter` and `exit` are unchanged; elaboration expands a tuple scope to its components |

## Alternatives

**Keep the statement form beside the block.** Fewer braces, but the exit
point is wherever the enclosing block ends. The owner chose a body always.

**A comma list, Python's form** (`with a as x, b as y { .. }`). No tuple
ambiguity to resolve, but the owner preferred the tuple look, and the
structural `Scope` makes the tuple unambiguous.

**A parenthesized group that is not a tuple value.** Resolves the
ambiguity by a parsing rule only; a tuple of scopes held in a variable or
passed to generic code would not be a scope. The structural
implementation covers both.

**Keep naming the key by a pair pattern.** Ambiguous once a tuple yields a
pair; see above.

**Keep the keyword `using`.** It also names the proof keyword of
`rewrite .. using`, and `with` reads as what it does.

## Prior art

- Python's `with a as x, b as y:` (2.7) and its parenthesized form
  (3.10); exits run in reverse order of entry.
- C#'s `using` statement and declaration (the declaration form lasts to the
  end of the enclosing scope, which this RFC removes).
- Rust has no scope statement; guards drop at the end of the enclosing
  block, the form this RFC moves away from.

## Unresolved questions

Recorded in [with-blocks](../../issues/with-blocks.md): W1, the spelling of
the key binder (`with<k>`, recommended), and W2, reserving `with` with the
lookup method renamed `get_with` (recommended).

Implementation, after acceptance, in one vertical slice: parser
(`with`, the binder, the tuple head, errors for `using` and a missing
body); typing (the structural `Scope` for tuples); elaboration (the
existing `using` lowering, with a tuple scope expanded to its components);
the migration of every `using` statement.
