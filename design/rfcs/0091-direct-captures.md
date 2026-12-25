# RFC 0091: Direct captures for runtime closures

- **Status:** draft
- **Issue:** issues/direct-captures.md
- **Supersedes:** none

## Summary

```
xs.iter().map(|x| x.price).sum()
xs.iter().map([rate] |x| x.price.wrapping_mul(rate)).sum()
xs.iter().any([&allowed] |x| allowed.contains(&x.id))
```

The first callback has an empty environment. The second owns `rate`.
The third borrows `allowed` for an immediate call. Read the list to find
every enclosing runtime binding the closure acquires. No capture list
means no captures. These are design examples. The iterator library and
[explicit lending](0092-receiver-lending.md) can ship independently.

This is the direct-capture revision of [RFC 0024](https://github.com/nikhilgarg28/proverb/pull/128).
It amends that accepted design and retains its tuple and Core
rules. The [chapter 91 patch](../../spec/91-proposed-direct-captures.md)
identifies each affected rule family. It replaces inferred runtime
captures and `move` from [chapter 4](../../spec/04-functions.md) and
[the owning-closure decision](../owning-closures.md). Acceptance would
authorize a coordinated source migration. The implementation branch exercises the proposed syntax. This draft
leaves existing verdicts unchanged.

## Motivation

A lazy adapter stores its callback after the call to `map` returns.
A callback passed to an immediate consumer can borrow caller places.
The old spelling `move` conflates storage with a choice applied to every
capture. A list lets a reader distinguish a copied counter from a counter
that the caller will see change.

```
fn twice(next: || -> usize) -> usize { let first = next(); next() }

fn example() -> usize {
    let n = 0usize;
    twice([mut n] || {
        let old = n;
        n = n.wrapping_add(1);
        old
    })
}
```

The outer `n` stays immutable. With an outer `let mut n` and `[&mut n]`,
each call instead updates the caller's counter. A mutable owned field
still requires a receiver permitting writes when called.

## Design

| Entry | Effect at construction | Access inside |
|---|---|---|
| `[x]` | Copy or move | Immutable owned binding |
| `[mut x]` | Copy or move | Mutable owned binding |
| `[&x]` | Hold a shared place | Read |
| `[&mut x]` | Hold an exclusive place | Read or update the original |

Use `let limit: u32 = config.limit;` before `[limit]`. Every entry
inherits its binding's type. A field, rename, initializer, annotation,
rest entry or implicit capture is outside this grammar. A mixed list such
as `[config, &log, &mut stats]` remains second-class. A missing capture
diagnostic points to the use and the list. It should offer a choice of
legal modes without silently moving a non-Copy value.

### A stored mapper

Schematic library code for the interface expected by `map`:

```
trait Mapper<T> {
    type Output;
    type Needs: ?Discard + Fungible;
    fn apply(&mut self, x: T) -> Self::Output needs(&Self::Needs);
}
struct Map<I, F> { it: I, f: F }
```

For `Range<u32>` and `[rate] |n| n.wrapping_mul(rate)` with `rate: u32`,
the implementation has one field `rate: u32`, `Output = u32` and
`Needs = ()`. The generated method reads `self.rate`. The adapter can
call it repeatedly or drop it uncalled. If the mapper consumes a field,
it cannot satisfy this method. A method taking `self` by value can allow
consumption. The closure needs no built-in family of callable traits.

```
using allowed.lend() as a {
    xs.iter().filter([a] |x| a.contains(&x.id)).count()
}
```

Here `[a]` copies a handle. The callable borrows the corresponding
`Alive` on each call. `[&allowed]` would be a direct loan and cannot
be stored by this filter. No conversion takes place in the capture list.
A library adapter combines the two `Needs` and proves its own iterator
laws. A plain callable bound alone proves no relation between input
and output. The iterator build declares
`type Needs: ?Discard + Fungible` on both the source and the callable.
Nested tuples can share a permission. Distinct scope keys still require
distinct evidence. No mutable ambient requirement is inferred.

### Current implementation

A closure-typed parameter promises that the callback cannot escape.
A generic parameter such as `f: F` can store its value. An implementation
that happens to call `f` immediately gives the caller no stronger guarantee.
For a named closure, direct loans begin at the binding. Passing the value
to an immediate consumer does not shorten its enclosing block.

The compiler checks calls in a stored callback body even when the literal
has a result annotation. For example, the range in the following callback
determines the output and the read of `r` determines the permission.

```
using limit.lend() as r {
    once(1u32).flat_map([r] |x| -> Range<u32> x..r.get()).count()
}
```

The generated record stores the handle. The generated method borrows the
shared requirement at invocation. The ordinary checker validates that
method and every pull. The same mechanism works for a generator with no
arguments. The [Proverb tests](../../examples/iterators/tests/) cover stored
and immediate callbacks, including user-defined sources.

### What changes in the lowering

Keep C1's generated trait, C2's rejection of stale mutable facts, C3's
tuple-of-places checks, C4's recursion limit and C5's ordinary passing
modes. Replace the discovery of free places with ordered construction
of the listed environment. The borrowed places are arguments of the call,
so `f([&x] || .., change(&mut x))` follows the rule for `f(&x, change(&mut x))`:
both are accepted, and both see `x` after the change. The compiler passes
them beside the closure, and copies no function that takes one. For `[&step]` with
`step < 1000`, prove that fact at the loan. For `[step]`, prove it for
the copied field. For `[mut step]`, a second call cannot assume it.

RFC 0080 removes `put` and `take`. Pass a logical environment explicitly,
because arbitrary logical values need no Fungible law. Borrow pinned
tokens in place. Separate storage, invocation and erasure. The chapter
specifies the generic and proof dependencies and the mixed-record case.

## Rules

| Rule | Examples |
|---|---|
| `syntax.closure.direct` | `litmus-packages/direct-captures/direct.accept.json`, `litmus-packages/direct-captures/initializer.reject.json`, `litmus-packages/direct-captures/empty.accept.json`, `litmus-packages/direct-captures/move-prefix.reject.json` |
| `fn.capture.names` | `litmus-packages/direct-captures/direct.accept.json`, `litmus-packages/direct-captures/absent.reject.json`, `litmus-packages/direct-captures/duplicate.reject.json`, `litmus-packages/direct-captures/rest.reject.json` |
| `fn.capture.mode` | `litmus-packages/direct-captures/private.accept.json`, `litmus-packages/direct-captures/immutable.reject.json`, `litmus-packages/direct-captures/caller.accept.json`, `litmus-packages/direct-captures/shared.reject.json` |
| `fn.capture.call` | `litmus-packages/direct-captures/private.accept.json`, `litmus-packages/direct-captures/immutable.reject.json`, `litmus-packages/direct-captures/caller.accept.json`, `litmus-packages/direct-captures/shared.reject.json` |
| `fn.capture.storage` | `litmus-packages/direct-captures/stored.accept.json`, `litmus-packages/direct-captures/lent.reject.json` |
| `elab.capture.facts` | `litmus-packages/direct-captures/stable.accept.json`, `litmus-packages/direct-captures/stale.reject.json` |
| `elab.capture.environment` | `litmus-packages/direct-captures/mixed.accept.json`, `litmus-packages/direct-captures/later-write.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Preserve unnamed owned environments and the existing callback type syntax. |
| Contracts, logic and proofs | Check laws, proof dependencies and scope keys before erasure. D111 named proofs retain their original snapshots. |
| Ownership and permissions | A direct loan bars storage. Linear captures must be accounted for even on early exit. |
| Erasure and runtime behavior | Keep RFC 0024's tuple convention. Compare real and split tuples through the same generic call, including nested and erased parts. |
| Modules, compilation and caching | Key generated declarations by resolved signature and private literal identity. Include body-only bounds, hidden witnesses and proof dependencies. Recheck generic dispatch through Any using the current witness rules. |
| C interoperability | No environment in a function pointer. No new extern representation. |
| Diagnostics | Distinguish missing capture, illegal move, insufficient access and escaping borrow at their source spans. |
| Trust model and Lean model | Check ordinary records, holds, proofs and trait calls. Add no trusted primitive. |

## Alternatives

Inference hides environment changes when editing a body. A rest entry
restores that ambiguity. Initializers save a preceding binding but add
scope and evaluation rules. Implicit lending would make `&x` depend on
the accepting API. A single method's receiver already states call mode.

## Prior art

[C++ capture lists](https://eel.is/c++draft/expr.prim.lambda.capture)
also distinguish reference and value capture. [Rust closures](https://doc.rust-lang.org/reference/types/closure.html)
infer capture paths. Here the programmer lists bindings exhaustively.

## Unresolved questions

[Review choices and migration](../../issues/direct-captures.md) tracks
formal acceptance and migration of earlier examples. The build exercises
the direct-capture package cases, including stale facts and later writes.
Keep the logic closure grammar separate. Full correspondence with Lean,
including cleanup of partially consumed environments and both shared and
specialized execution, remains a separate verification task.
