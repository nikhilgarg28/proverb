# RFC 0077: Logical results from function bodies

- **Status:** draft
- **Issue:** issues/logical-results-from-bodies.md
- **Supersedes:** none

## Summary

A function with a body may give logical results, as trusted bodyless
functions already do: `fn enter(&self) -> (k: Lifetime, x: Ref<k, T>)
gives(Alive(k)) { begin_shared(&self.value) }`. Today Core says "only a
trusted function, which has no body, has logical results" (`core.check.call`),
and elaboration stops at any such body.

This RFC changes three existing rules. It authorizes:

- the Core return rule for logical results (`core.check.return`);
- the surface rule for how a body gives its keys back (`fn.result.logical`);
- finding a returned permission by its type with the keys in place
  (`fn.contract.return`).

The owner chose "any function may have logical results" on 2026-12-13
(issue L1). Two choices remain open: L2 (may a body return the result
alone?) and L3 (which named results are keys?).

A build of all three rules exists on branch `claude/logical-results-types`:
the Core rule in Lean and Rust, the type checker in Rust and the Lean
reference, and elaboration. The examples below were run against that
build. They have not run on `main`.

## Motivation

The standard library's `Scope`/`Lending` work needs a method that lends a
place and hands back the fresh lifetime with the reference:

```
impl<T> Lending for Cell<T> {
    fn enter(&self) -> (k: Lifetime, x: Ref<k, T>) gives(Alive(k)) {
        begin_shared(&self.value)
    }
}
```

`begin_shared` is trusted and bodyless, so it may give a logical result.
`enter` has a body, so it may not. Every wrapper around a key-giving
function hits the same wall: a trait member that gives a key, a generic
function passing one through, a constructor that hands out a fresh
`Lifetime`.

## Design

```
trait Mint {
    fn mint(&self) -> (key: Lifetime, r: Ref<key, u32>) gives(Alive(key));
}

// the result alone: its type names the key, which the call gives
fn pass<M: Mint>(m: &M) -> (k: Lifetime, r: Ref<k, u32>) gives(Alive(k)) {
    m.mint()
}

// every result, as a tuple
fn rename<k: Lifetime>(r: Ref<k, u32>) -> (j: Lifetime, x: Ref<j, u32>) {
    (k, r)
}

// rejected (P0200): `u32` names no key, so the body returns `(key, value)`
fn lost(x: u32) -> (j: Lifetime, y: u32) { x }
```

- **Which results.** A named result whose type is a *key* is a logical
  result: an opaque logical type declared `Copy`, such as `Lifetime`
  (issue L3). It is a binder of the signature, not a part of the run-time
  result. A named result of any other logical type, such as `Nat`, stays a
  part of the result, returned in the tuple, as RFC 0005's
  `-> (value: u32, witness: Nat)` example already requires.
- **Calls.** A call binds the callee's keys first, then its other `gives`
  entries (`core.check.call`). The call's result type, and each permission
  it gives, names that call's keys. In
  `let a = m.mint(); let b = n.mint();`, `a` is a `Ref` at the first key
  and `b` at the second.
- **Returns, tuple form.** The body returns every result in order. Each
  key position is an immutable logical local or parameter.
- **Returns, value form.** The body returns the result alone when the
  result's type names every key. The keys are then read off the value's
  type (issue L2). A body ending in a call passes on that call's keys.
  When the type does not name every key, the tuple form is the only form.
- **Permissions.** At a return with no `#` entries, each permission the
  function gives is found by its exact type (`fn.contract.return`), with
  the keys the return gives in place. In `pass`, `Alive(k)` with `k` the
  key `m.mint()` gave is the `Alive` that call gave.
- **Core.** `return (o; t..)` takes the keys as its first terms. Each is
  completed at its type with the earlier ones in place. The result's type
  and the later entries are checked with all of them in place
  (`core.check.return`). A program check requires the keys to come before
  the other `gives` entries, none to be a permission, and an accessor to
  have none (`core.check.call`).

Logic functions are unchanged: each of their results is logical already.

## Rules

| Rule | Examples |
|---|---|
| `fn.result.logical` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-as-tuple.accept.prvb`, `litmus/fn-result/key-read-off-value.accept.prvb`, `litmus/fn-result/key-not-named.reject.prvb` |
| `fn.contract.return` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb` |
| `core.check.call` | `litmus/fn-result/key-from-tail-call.accept.prvb` |
| `core.check.return` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-as-tuple.accept.prvb`, `litmus/fn-result/key-read-off-value.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |

The reject side of `core.check.call` and `fn.contract.return` has no
source example here. The Core conditions this RFC adds (keys first, no
permission key, no accessor keys) describe programs that elaboration
never produces from source: the type checker decides which results are
keys, and an accessor's results are places. The Lean kernel cases on the
build branch test them on Core programs. For `fn.contract.return`, a body
that gives a permission it does not hold already has no diagnostic on the
new elaboration path. The case `fn f<k: Lifetime>(r: Ref<k, u32>) ->
(j: Lifetime, x: Ref<j, u32>) gives(Alive(j)) { r }` stops there, and a
reject example will come with that diagnostic, which is outside this RFC.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A call's result type names the call's own keys. A trait member may give keys, and its implementations give them from their bodies |
| Contracts, logic and proofs | A body's `gives` may name its keys. The Core return completes each key's term before the result and proofs are checked |
| Ownership and permissions | A permission given back is found by exact type with the keys in place: in `pass`, the `Alive` the inner call gave |
| Erasure and runtime behavior | None: keys are logical and erased; the run-time result is the other results |
| Modules, compilation and caching | None |
| C interoperability | None: a function with logical results is not callable from C, as today |
| Diagnostics | A body that returns the result alone when its type does not name every key reports P0200 against the full tuple |
| Trust model and Lean model | The Lean Core model checks the new return rule (three new kernel cases). The Lean type reference mirrors the key and form rules |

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
- L3: are keys exactly the opaque logical types declared `Copy`?
  Recommended (a), yes.

Implementation sequence: the build exists on `claude/logical-results-types`
(Core Lean then Rust, type checker Rust and Lean reference, elaboration).
After acceptance it goes to `main` as a build PR. The litmus marks are
recorded there, with lean-compare at 0 disagreements and the Core kernel
cases passing.
