# RFC 0238: Ending an owned enum after a pattern fails

- **Status:** accepted
- **Issue:** issues/failed-patterns.md
- **Supersedes:** none

## Summary

When a pattern fails, check the variants that can still occupy the
place before requiring the program to consume a linear payload.

## Motivation

```proverb
#[derive(!Discard)]
struct T { n: u32 }
fn end(t: T) { let T { .. } = t; }
fn f(x: Option<T>) { if let Some(t) = x { end(t); } }
```

The function consumes every T it can receive. On the path where x is
None there is no T to consume.
[Nikhil's decision](https://github.com/nikhilgarg28/proverb/pull/1241#issuecomment-8273325078)
also covers fields and generic payloads.

## Design

At implicit cleanup of an owned enum, including a field, consider every
outer variant still possible for that value on the arriving path. A failed
variant test excludes that variant if its subpatterns cannot fail. Keep
a variant if a guard or a later test could have failed instead. At a
merge take the union of the possibilities. An assignment on a failing
path ends the old value under this same rule. The new value has its own
obligations. A successful move leaves nothing to clean up.

If the enum itself is marked `!Discard`, it still requires explicit use.
Otherwise implicit cleanup is allowed when no remaining variant holds
a value that must be used. Run the ordinary drops of the active variant,
including their permission checks.
This rule neither consumes an enum merely because a pattern failed nor
permits ignoring a linear payload on a successful match.

Assume T is linear and end consumes a T. The option examples use
`Option<T>` unless a generic payload is shown.

| Example | Result at cleanup |
|---|---|
| `if let Some(t) = x { end(t); }` | Accept. Only None remains. |
| `let Some(t) = x else { return; }; end(t);` | Accept on both paths. |
| `while let Some(t) = x { end(t); break; }` | Accept. Normal back edges would need a new x. |
| `match x { Some(t) => end(t), _ => {} }` | Accept. The wildcard covers None. |
| The same tests on `s.0` | Accept. The fact concerns this field only. |
| Return t from Some and return a default from None for `Option<X>` with `X: ?Discard` | Accept when the default is produced on demand. None has no X. |
| `enum Tri<X: ?Discard> { A(X), B(X), C }`, only A(t) handled | P0311. B may still hold X. |
| `match x { Some(t) if c => end(t), _ => {} }` | P0311. A false guard can leave Some. |
| `if let Some(t) = x && c { end(t); }` | P0311. The chain can fail after matching Some. |
| The enum itself has `#[derive(!Discard)]` | P0311 even for an empty remaining variant. |
| `enum E<X: ?Discard> { A(X), B(G), C }` at T, with only A handled | Accept. B holds an ordinary guard G. Run its Drop when B is active. |
| `if let Tri::A(t) = x { end(t); } else if let Tri::B(t) = x { end(t); }` | Accept. The second failure leaves only C. |
| `if let Some(t) = m { end(t); end(t2); } else { m = Some(t2); fin(m); }` | Accept. The assignment ends None and fin consumes the replacement. |
| Assign `Some(new_t)` on failure | The replacement must be used. The old None fact has expired. |
| Only `Some(Some(t))` handled on a nested option | P0311 for now. The inner test can fail, so outer Some remains possible. |

## Rules

| Rule | Examples |
|---|---|
| `ops.pat.linear` | `litmus-packages/failed-patterns/none.accept.json`, `litmus-packages/failed-patterns/guard.reject.json` |

## Interactions

Proposed RFC 0237 addresses where to clean up a remaining field at a merge.
This rule determines whether that cleanup is permitted. Neither
changes the requirements on a place behind a borrow.

## Alternatives

Looking only for uses in the fallback misses implicit cleanup on return
and loses the distinction between a failed tag test and a failed guard.

## Prior art

[Chapter 31](../../spec/31-proposed-patterns-and-matching.md) already
describes what the failure of an if-let chain establishes. The same
distinction applies when deciding which payloads remain possible.

## Unresolved questions

None. [Nikhil’s decision](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) accepts this RFC and closes the [decision issue](../../issues/failed-patterns.md).
