# RFC 0077: Logical results from function bodies

- **Status:** draft
- **Issue:** issues/logical-results-from-bodies.md
- **Supersedes:** none

## Summary

A function with a body may give logical results, as trusted bodyless
functions already do: `fn enter(&self) -> (k: Lifetime, x: Ref<k, T>)
gives(Alive<k>) { begin_shared(&self.value) }`. Today Core says "only a
trusted function, which has no body, has logical results" (`core.check.call`),
and elaboration stops at any such body.

This RFC changes three existing rules. It authorizes:

- the Core return rule for logical results (`core.check.return`);
- the surface rule for how a body gives its keys back (`fn.result.logical`);
- finding a returned permission by its type with the keys in place
  (`fn.contract.return`).

The owner chose "any function may have logical results" on 2026-12-13
(issue L1). Four choices remain open: L2 (may a body return the result
alone?), L3 (which named results are keys?), L4 (how a loan's key is kept
from leaking) and L5 (the keys of a trait's member).

A build of all three rules exists on branch `claude/logical-results-types`:
the Core rule in Lean and Rust, the type checker in Rust and the Lean
reference, and elaboration. The examples were run against that build, with
RFC 0080's spelling `Alive<k>` applied since. The two `key-of-member`
examples (L5) are newer than the build and have not been run. None has run
on `main` with these rules.

## Motivation

Entering a scope (RFC 0087) gives a fresh logical key with the value:

```
trait Scope {
    type Key: Logical;
    type Inside<k: Self::Key>;
    fn enter(&self) -> (k: Self::Key, x: Self::Inside<k>) gives(Self::Held<k>, ..);
    ..
}
```

`Scope` is an ordinary trait, so a program should be able to implement it.
It cannot: `enter` has a body, and no rule says how a body gives `k`. An
implementation outside `std` that writes `(k: Nat, x: u32)` is rejected as
another signature than the trait's, and one that writes
`(k: Self::Key, x: u32)` has no body to write, since `(0, self.n)` is
rejected as a value of type `u32`. `std` implements `Scope` for its loans
only because the compiler accepts its own key types there.

Nothing in this is particular to scopes. Every wrapper around a key-giving
function hits the same wall: a trait member that gives a key, a generic
function passing one through, a constructor that hands out a fresh
`Lifetime`.

## Design

```
trait Mint {
    fn mint(&self) -> (key: Lifetime, r: Ref<key, u32>) gives(Alive<key>);
}

// the result alone: its type names the key, which the call gives
fn pass<M: Mint>(m: &M) -> (k: Lifetime, r: Ref<k, u32>) gives(Alive<k>) {
    m.mint()
}

// every result, as a tuple
fn rename<k: Lifetime>(r: Ref<k, u32>) -> (j: Lifetime, x: Ref<j, u32>) {
    (k, r)
}

// rejected (P0200): `u32` names no key, so the body returns `(key, value)`
fn lost(x: u32) -> (j: Lifetime, y: u32) { x }

// rejected (P0200): the arms give the keys of two calls
fn pick<M: Mint>(m: &M, n: &M, c: bool) -> (k: Lifetime, r: Ref<k, u32>) gives(Alive<k>) {
    if c { m.mint() } else { n.mint() }
}
```

- **Keys.** A key is a logical struct with no type parameters, at least
  one field not marked `pub`, and declared `Copy`, such as `Lifetime` or
  std's `AllocId` (issue L3). This is a property of the declaration, so a
  signature has the same shape in the file that defines the key as
  anywhere else. A named result of a key type is a logical result: a
  binder of the signature, not a part of the run-time result. A named
  result of any other logical type, such as `Nat`, stays a part of the
  result, returned in the tuple, as RFC 0005's
  `-> (value: u32, witness: Nat)` example already requires. No std function
  today names a key result other than the trusted lending steps, so no
  existing signature changes shape.
- **Keys of a trait's member.** A named result whose type is a logical
  associated type of the trait, `k: Self::Key`, is also a key (issue L5).
  An implementation's method has a key exactly where the trait's does,
  whatever type it chooses there: with `type Key = Nat`, `enter`'s
  `k: Nat` is a key, though a `Nat` result of any other function is not.
  So a caller that knows only `S: Scope` and a caller that knows the
  implementation see one shape.

  ```
  trait Issue {
      type Key: Logical;
      type Ticket<k: Self::Key>;
      fn issue(&self) -> (k: Self::Key, t: Self::Ticket<k>);
  }

  impl Issue for Desk {
      type Key = Nat;
      type Ticket<k: Nat> = u32;
      // `u32` does not name `k`, so the body gives both
      fn issue(&self) -> (k: Nat, t: u32) { (0, self.next) }
  }
  ```
- **Calls.** A call binds the callee's keys first, then its other `gives`
  entries (`core.check.call`). The call's result type, and each permission
  it gives, names that call's keys. In
  `let a = m.mint(); let b = n.mint();`, `a` is a `Ref` at the first key
  and `b` at the second. A key stays named for the rest of the body. A
  tuple pattern does not bind a call's key: the call's value is the other
  results.
- **Returns, tuple form.** The body returns the keys first, in the order
  written, then the other results. Each key is a logical generic parameter
  or an immutable local of the key type.
- **Returns, value form.** The body returns the result alone when the
  result's type names every key as an index argument (issue L2). The keys
  are inferred from the value's type, once for the whole value, as generic
  arguments are. Arms that give different keys do not agree (P0200), and
  each arm returns its own with `return`. A value whose type does not fix a
  key, such as `None` at `Option<Ref<j, u32>>`, is rejected (P0200), and so
  is one whose type does not name every key. A body ending in a call
  passes on that call's keys.
- **Permissions.** At a return with no `#` entries, each permission the
  function gives is found by its exact type (`fn.contract.return`), with
  the keys the return gives in place. In `pass`, `Alive<k>`, with `k` the
  key `m.mint()` gave, is the `Alive` that call gave. If none is held, the
  return is rejected (P0224).
- **Core.** `return (o; t..)` takes the keys as its first terms, which
  elaboration writes. Each is checked at its type with the earlier ones in
  place. The result's type and the later entries are checked with all of
  them in place (`core.check.return`). A program check requires the keys to
  come before the other `gives` entries, none to be a permission, and an
  accessor to have none (`core.check.call`).

Not covered, and unchanged by this RFC: logic functions, whose results are
all logical already; closures and function pointer types, which have no
keys; an accessor that names a key result, which has no source diagnostic
yet (Core rejects it).

## Rules

| Rule | Examples |
|---|---|
| `fn.result.logical` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-as-tuple.accept.prvb`, `litmus/fn-result/key-read-off-value.accept.prvb`, `litmus/fn-result/key-per-arm-return.accept.prvb`, `litmus/fn-result/key-of-member.accept.prvb`, `litmus/fn-result/key-of-member-left-out.reject.prvb`, `litmus/fn-result/key-not-named.reject.prvb`, `litmus/fn-result/key-not-fixed.reject.prvb`, `litmus/fn-result/key-arms-differ.reject.prvb`, `litmus/fn-result/key-not-bound-by-tuple.reject.prvb` |
| `fn.contract.return` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-per-arm-return.accept.prvb`, `litmus/fn-result/key-gives-not-held.reject.prvb` |
| `core.check.call` | `litmus/fn-result/key-from-tail-call.accept.prvb` |
| `core.check.return` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-as-tuple.accept.prvb`, `litmus/fn-result/key-read-off-value.accept.prvb` |

The Core conditions this RFC adds (keys first, no permission key, no
accessor keys) have no source reject example. They describe programs that
elaboration does not produce from source: the type checker decides which
results are keys and orders them first, and permissions are not keys. The
Lean kernel cases on the build branch test them on Core programs.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A call's result type names the call's own keys. A trait member may give keys, and its implementations give them from their bodies |
| Contracts, logic and proofs | A body's `gives` may name its keys. The Core return checks each key's term before the result and proofs |
| Ownership and permissions | A permission given back is found by exact type with the keys in place. The lending rule's condition that `Alive<k>` is consumed while the place is held is not in `begin_shared`'s signature (issue L4) |
| Erasure and runtime behavior | None: keys are logical and erased; the run-time result is the other results |
| Modules, compilation and caching | None |
| C interoperability | None: a function with logical results is not callable from C, as today |
| Diagnostics | P0200 for a value returned alone that does not name or fix every key, or whose arms give different keys. P0224 for a returned permission that is not held. Types show a call's key as "the key m.mint() gives" |
| Trust model and Lean model | The Lean Core model checks the new return rule (three new kernel cases). The Lean type reference mirrors the key and form rules. Key identity across calls is outside what the Lean type reference represents, so those examples are compared on verdicts only |

## Alternatives

- **Keep keys to trusted functions.** Every wrapper becomes a trusted
  function or is not written. Rejected by the owner (L1).
- **Tuple form only (L2 b).** `enter` would have to name the key the inner
  call gives, which no binding form can do today (`let (k, r) = ..` binds
  run-time values). The body would need a new pattern for the call's keys.
- **Every logical named result is a key (L3 b).** `-> (value: u32,
  witness: Nat)` would make `witness` a binder, which changes the accepted
  RFC 0005 examples. A `Nat` witness is a value the caller reads, not an
  index other types name.

## Prior art

Lean and Coq return dependent pairs whose second component's type names
the first (`Σ k, Ref k T`). Rust's `for<'a>` and
`std::thread::scope` hand a fresh lifetime to a closure instead of
returning it. Proverb returns it, as an existential the caller opens at
the call.

## Unresolved questions

- L2: may a body return the result alone when its type names every key?
  Recommended (a), yes. A decision card is open with the owner. The
  examples show (a).
- L3: are keys exactly the logical structs with no type parameters, a
  private field and `Copy`? Recommended (a), yes. The alternative is an
  explicit marker on the type.
- L4: `begin_shared` and `begin_mutable` give `Alive<k>` without saying
  that it must be consumed while the place is held. Until now no signature
  could hand their key out of the body that called them. With this RFC a
  std body could. Both are private to `std::lifetime`, so only that module
  can call them. Recommended (a): state in `life.lend` that only a
  `Scope::enter` or `ScopeMut::enter` implementation, whose caller pins
  the permission (`core.check.enter.pinned`), may return their key, and
  review std for it; (b) put the condition into their signatures, which
  needs a lending redesign.
- L5: is a result of the trait's own logical type a key in every
  implementation, whatever type the implementation gives it? Recommended
  (a), yes. Under (b), keys only by L3, `type Key = Nat` could not
  implement `Scope`: its `enter` would have another shape than the trait's.

Implementation sequence: a build of the rules except L5 exists on
`claude/logical-results-types` (Core Lean then Rust, type checker Rust and
Lean reference, elaboration), written before RFC 0080 and to be redone on
`main`, whose Core has taken the return rule since.
After acceptance it goes to `main` as a build PR. The litmus marks are
recorded there, with lean-compare at 0 disagreements and the Core kernel
cases passing.
