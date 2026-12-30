# RFC 0207: Ignored fields stay in let places

- **Status:** accepted
- **Issue:** issues/ignored-fields-in-let-places.md
- **Supersedes:** none

## Summary

In a by-value `let` from an owned place, `_` and `..` bind nothing and
move nothing. An ignored field remains where it was. This records
the existing compiler behavior. [Nikhil's decision](https://github.com/nikhilgarg28/proverb/pull/1035#issuecomment-8212304888)

## Motivation

The previous elaboration row described cleanup of every unbound field.
That disagreed with the compiler when the initializer was an owned
place whose ignored field could still be used.

## Design

For `let S { a, b: _ } = p;`, a non-Copy `a` moves from `p` and `p.b`
remains available. If still there when `p` ends, `p.b` is dropped.
The same rule applies to tuple fields and `..`. A whole wildcard
`let _ = p;` leaves the entire owned place available. For a temporary
initializer, the unbound remainder is dropped.

| Example | Verdict |
|---|---|
| `let S { a, .. } = p; consume(a); consume(p.b);` | accepted |
| `let (a, _) = p; consume(a); consume(p.1);` | accepted |
| `let _ = p; consume(p);` | accepted |
| `let (a, _) = make();` where the initializer is a temporary | accepted and drops the remainder |
| `let S { a, b: _ } = p; consume(a); take_whole(p);` with a moved field | P0304 |
| `let S { a, b: _ } = p;` where `S` implements `Drop` and `a` must move | P0304 |
| `let (a, _) = p; eat(a); eat(p.1);` with linear fields | P0245 under `ops.pat.linear` |

## Rules

| Rule | Examples |
|---|---|
| `ops.pat.let-place` | `litmus-packages/ignored-let-fields/record-rest.accept.json`, `litmus-packages/ignored-let-fields/tuple-wildcard.accept.json`, `litmus-packages/ignored-let-fields/whole-wildcard.accept.json`, `litmus-packages/ignored-let-fields/temporary.accept.json`, `litmus-packages/ignored-let-fields/whole-after-field.reject.json` |
| `elab.table` | `litmus-packages/ignored-let-fields/record-rest.accept.json`, `litmus-packages/ignored-let-fields/tuple-wildcard.accept.json`, `litmus-packages/ignored-let-fields/whole-wildcard.accept.json`, `litmus-packages/ignored-let-fields/temporary.accept.json`, `litmus-packages/ignored-let-fields/root-has-drop.reject.json` |
| `ops.pat.linear` | `litmus-packages/ignored-let-fields/ignored-linear.reject.json`, `litmus-packages/ignored-let-fields/tuple-wildcard.accept.json` |
| `values.open.move` | `litmus-packages/ignored-let-fields/record-rest.accept.json`, `litmus-packages/ignored-let-fields/root-has-drop.reject.json` |
| `values.open.use` | `litmus-packages/ignored-let-fields/whole-after-field.reject.json`, `litmus-packages/ignored-let-fields/whole-wildcard.accept.json` |

## Interactions

The existing linear-pattern restriction still applies. The timing of
cleanup for temporary initializers follows the ordinary drop rules.

The seven rows are executable examples in
[`litmus-packages/ignored-let-fields/`](../../litmus-packages/ignored-let-fields/).

## Alternatives

Dropping the ignored field at the binding would reject a later use of it
and could run its destructor earlier than it runs today.

## Prior art

Rust permits partial moves in destructuring let patterns on suitable
types and retains the unbound fields of the original value.

## Unresolved questions

By-value `match` is a separate decision. [Issue #1042](https://github.com/nikhilgarg28/proverb/issues/1042)
