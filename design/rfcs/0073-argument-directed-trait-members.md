# RFC 0073: Arguments choose among the implementations of one trait

- **Status:** proposed
- **Issue:** issues/argument-directed-trait-members.md
- **Supersedes:** none

## Summary

When a type has several methods of one name and every one is a member of
the same trait at different trait arguments (`impl Truncate<u8> for u16`,
`impl Truncate<i8> for u16`), a call of that name is a call of the trait's
member with the receiver type as `Self` and the trait's arguments found
from the call's arguments. `u16::truncate(3u8)` then means
`<u16 as Truncate<u8>>::truncate(3u8)`. Today `mod.method.clash` makes the
call ambiguous (P0219). Candidates from different traits, or an inherent
method among them, are unchanged.

The owner chose this on 2026-12-13 (issue A1), for the standard library's
`Truncate<S>`, whose `T::truncate(x)` spelling he chose the same day.

## Motivation

```
trait Truncate<S> { fn truncate(x: S) -> Self; }
impl Truncate<u8> for u16 { .. }
impl Truncate<i8> for u16 { .. }

fn f() -> u16 { u16::truncate(3u8) }   // P0219 today: `u16` has 2 methods named `truncate`
```

The standard library provides one implementation of `Truncate<S>` per pair
of integer types, as Rust's `From` and `TryFrom` are. Without this RFC
every call has to be written `<u16 as Truncate<u8>>::truncate(x)`, which
names a type the argument already shows.

## Design

`mod.method.clash` gains a case before its ambiguity rule:

```
trait Make<S> { fn make(x: S) -> Self; }
impl Make<u8> for u16 { fn make(x: u8) -> u16 { 1 } }
impl Make<bool> for u16 { fn make(x: bool) -> u16 { 2 } }

fn a() -> u16 { u16::make(3u8) }     // accepted: Make<u8>
fn b() -> u16 { u16::make(true) }    // accepted: Make<bool>
fn c() -> u16 { u16::make(3u32) }    // rejected: P0225, no Make<u32> for u16
fn d() -> u16 { u16::make(3) }       // rejected: P0225, the literal is an i32
```

- **When.** Every applicable candidate is a member of an implementation of
  one trait, at different trait arguments. An inherent method among them
  keeps precedence as today; a member of a second trait keeps the call
  ambiguous (P0219).
- **Meaning.** The call is the trait member's call with `Self` the receiver
  type and the trait's arguments as new inference variables, exactly as
  `<u16 as Truncate<_>>::truncate(x)` would be. The arguments are checked
  against the member's signature, which fixes the trait's arguments; the
  call's bound `u16: Truncate<S>` is then met by one implementation, or
  rejected (P0225).
- **Literals.** The arguments are checked as at any generic call: an
  unsuffixed literal that nothing else fixes is an `i32` (`types.primitive`),
  and the implementations do not choose its type (issue A2). This is
  Rust's behavior.
- **Both call forms.** The path form `T::name(..)` and the method form
  `x.name(..)` are covered; in the method form the receiver value is the
  `self` argument, as for any method.
- **Unchanged.** The desired result type is not used to choose
  (`gen.member.qualified`). Qualified calls are unchanged.

## Rules

| Rule | Examples |
|---|---|
| `mod.method.clash` | `litmus/mod-method/one-trait-arguments-choose.accept.prvb`, `litmus/mod-method/one-trait-no-application.reject.prvb`, `litmus/mod-method/one-trait-ambiguous-arguments.reject.prvb`, `litmus/mod-method/two-traits-still-clash.reject.prvb` |
| `gen.member.qualified` | `litmus/mod-method/one-trait-arguments-choose.accept.prvb`, `litmus/mod-method/two-traits-still-clash.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A short call may now name a trait member whose trait arguments the call's arguments fix |
| Contracts, logic and proofs | None: the call is the trait member's call, with that member's contract |
| Ownership and permissions | None: receiver modes and argument modes are the member's |
| Erasure and runtime behavior | None: the selected implementation is the one the qualified form selects |
| Modules, compilation and caching | Adding an implementation of the same trait at new arguments no longer makes existing short calls ambiguous; adding a same-named member of another trait still does |
| C interoperability | None |
| Diagnostics | A call no implementation meets reports P0225 for its bound, not P0219 |
| Trust model and Lean model | The Lean type reference makes the same choice |

## Alternatives

- **Keep the clash.** Users write `<u16 as Truncate<u8>>::truncate(x)`.
  Rejected by the owner: the argument already names the source type.
- **Choose across traits too.** Argument types would also pick between
  different traits' same-named members. Wider than Rust, and a new
  implementation of an unrelated trait could change which function an
  existing call runs.
- **Let the implementations type a literal (A2 b).** `u16::truncate(3)`
  would pick the one implementation whose source type holds `3`. Not in
  Rust, and an added implementation would silently change the literal's
  type.

## Prior art

Rust resolves `u16::from(3u8)` as `<u16 as From<_>>::from`, inferring the
trait's argument from the call; an unsuffixed literal falls back to `i32`.

## Unresolved questions

A2 is recommended (a) and is what the examples show. Otherwise only
acceptance.

Implementation sequence (build PR, after acceptance):

1. Lean type reference: the one-trait case at each call form.
2. Rust type checker: the same, with lean-compare at 0 disagreements.
3. The examples run; litmus marks are recorded.
