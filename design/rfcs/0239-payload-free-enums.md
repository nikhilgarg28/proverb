# RFC 0239: Naming every variant of a payload-free linear enum

- **Status:** proposed
- **Issue:** issues/payload-free-enums.md
- **Supersedes:** none

## Summary

A by-value match that explicitly names every variant of a payload-free
`!Discard` enum consumes the enum. This records [Nikhil’s decision](https://github.com/nikhilgarg28/proverb/issues/1266#issuecomment-8275725705)
and asks when the value becomes unavailable inside an arm.

## Motivation

```proverb
#[derive(!Discard)]
enum U { A, B }

fn finish(x: U) { match x { U::A => {}, U::B => {}, } }
```

Both cases have been handled. Today the compiler still requires a use
of x because neither arm can bind a payload.

## Design

Every declared variant must appear in an unguarded pattern that names
it. A guard can fail. A wildcard or a binding of the whole value names
no variant. Thus `match x { U::A => {}, _ => {} }` and
`if let U::A = x {}` leave x owed. A match on `&x` only looks.

An unguarded or-pattern names each of its alternatives. For example,
`match x { U::A | U::B => {} }` consumes x.

The enum must itself be the scrutinee. Matching a pair with
`match p { (U::A, _) => {}, (U::B, _) => {} }` leaves p.0 owed.
[#1229](https://github.com/nikhilgarg28/proverb/issues/1229) tracks nested patterns.

Payload-free means every variant has zero fields, counting erased
fields too. An enum such as `enum U { A(@(p)), B }` has a payload
and stays under RFC 0235.

For `#[derive(!Discard)] enum O { A }`, the irrefutable pattern
`let O::A = x;` names every variant and consumes x.

The following function is accepted today and would be refused because
the last expression uses a consumed value.

```proverb
fn f(x: U) -> U { match x { U::A => {}, U::B => {}, } x }
```

Use `match &x { U::A => {}, U::B => {}, }` to inspect x and return it.

## Rules

| Rule | Examples |
|---|---|
| `values.match.move` | `litmus-packages/payload-free-enums/finish.accept.json`, `litmus-packages/payload-free-enums/one.accept.json`, `litmus-packages/payload-free-enums/reuse.reject.json`, `litmus-packages/payload-free-enums/look.accept.json`, `litmus-packages/payload-free-enums/look-only.reject.json`, `litmus-packages/payload-free-enums/guard.reject.json`, `litmus-packages/payload-free-enums/wildcard.reject.json`, `litmus-packages/payload-free-enums/if-let.reject.json`, `litmus-packages/payload-free-enums/nested.reject.json`, `litmus-packages/payload-free-enums/or.accept.json` |

## Interactions

[RFC 0235](0235-plain-enum-payloads.md) continues to govern enums
with payloads. Borrowed matches and the obligation to use a linear
value on every path otherwise keep their existing rules.

At 1904b28837 a source scan found **zero affected programs**. The 80
standard library files, 2,783 single-file litmus programs and 3,556
Proverb sources in 3,096 package fixtures contained respectively 0, 18
and 9 explicit `!Discard` enum declarations. All 27 had payloads.
These counts exclude this proposal’s new examples.

## Alternatives

Allowing a wildcard to consume the value would silently discharge a
new variant when the enum grows. Requiring a payload binding leaves
no way to finish the example by naming the variants.

## Prior art

Rust permits inspecting a fieldless enum by matching its variant names
without moving the scrutinee. It has no corresponding `!Discard`
obligation.

## Unresolved questions

`fn choose(x: U) -> U { match x { U::A => x, U::B => x } }` is accepted
today. I propose consuming x when an unguarded arm commits, before
its body runs, as for a named consuming arm in RFC 0235. This would
refuse both uses. Matching on `&x` leaves the original available.
The [decision issue](../../issues/payload-free-enums.md) asks Nikhil
to confirm this timing before implementation.
