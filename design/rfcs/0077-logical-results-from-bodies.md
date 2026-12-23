# RFC 0077: A function's named results are one dependent tuple

- **Status:** proposed
- **Issue:** issues/logical-results-from-bodies.md
- **Supersedes:** none

## Summary

A function that names several results returns one dependent tuple. RFC 0081
says so for tuple types in general, and the compiler already works this way
for a result such as `-> (n: Nat, t: Tag<n>)`. It does not for an opaque
logical type such as `Lifetime`, or for a trait's associated type such as
`Self::Key`: there a named result is a binder outside the result, allowed
only in `std`. This RFC removes that exception. One rule covers every
function, in `std` or not, trusted or with a body:

- `fn.result.logical`: what a named result is, how a body returns it and
  how a caller takes it;
- `fn.contract.return`: a permission a function gives is found with the
  named results replaced by the values returned;
- `core.check.call` and `core.check.return`: any function, not only a
  trusted one, may have logical results in Core;
- `core.check.trait`: an implementation's function has as many logical
  results as the trait's member, and names them and its parameters itself,
  whatever its implementation's own indices are called;
- `core.syntax.functions`: a Core signature binds each name once;
- `core.check.enter.pinned`: what a scope holds may be of a `Copy` type,
  such as `()`, and is then copied to `exit`.

The owner chose "any function may have logical results" on 2026-12-13
(issue L1), and on 2026-12-23 left the remaining choices to the agent,
asking that any user type can implement `Scope` and `ScopeMut` (issue L2 to
L5). They are recorded as the agent's decisions.

## Motivation

Entering a scope (RFC 0087) gives a logical key with the value:

```
trait Scope {
    type Key: Logical;
    type Inside<k: Self::Key>;
    fn enter(&self) -> (k: Self::Key, x: Self::Inside<k>) gives(Self::Held<k>, ..);
    ..
}
```

`Scope` is an ordinary trait, so a program should be able to implement it.
It cannot. An `enter` outside `std` that is written `(k: Nat, x: u32)` is
rejected as another signature than the trait's, and one written
`(k: Self::Key, x: u32)` has no body to write, since `(0, self.n)` is
rejected as a value of type `u32`. `std` implements `Scope` for its loans
only because the compiler accepts its own key types there.

Nothing in this is particular to scopes. A wrapper around a function that
gives a `Lifetime`, a trait member that gives a key and an allocator that
hands out a fresh opaque id all hit the same wall.

## Design

```
trait Mint {
    fn mint(&self) -> (key: Lifetime, r: Ref<key, u32>) gives(Alive<key>);
    fn end<key: Lifetime>(&self) needs(Alive<key>);
}

// a body that ends in a call with the same result passes it on
fn pass<M: Mint>(m: &M) -> (k: Lifetime, r: Ref<k, u32>) gives(Alive<k>) {
    m.mint()
}

// or returns the tuple
fn rename<k: Lifetime>(r: Ref<k, u32>) -> (j: Lifetime, x: Ref<j, u32>) {
    (k, r)
}

// a caller takes it apart as any tuple
fn read<M: Mint>(m: &M) -> u32 {
    let (k, r) = m.mint();           // r: Ref<k, u32>, and Alive<k> is held
    let v = r.get();
    m.end<k>();
    v
}

// rejected (P0200): the result is a pair
fn same<k: Lifetime>(r: Ref<k, u32>) -> (j: Lifetime, x: Ref<j, u32>) { r }
```

- **One shape.** `-> (a: A, b: B<a>)` is the dependent tuple type
  `(a: A, B<a>)`, whatever `A` is. The names are also in scope in `gives`.
- **Return.** A body returns the tuple. Each part is checked with the
  earlier parts' values in place of their names, as for any tuple
  expression checked against a dependent type (`types.tuple.dependent`).
  A tail call returns its callee's tuple.
- **Take.** `let (k, r) = f();` binds the parts, and the type of `r` and
  the permissions `f` gives name `k`. Each call's parts are its own, so a reference
  from one call never has the type of another call's key.
- **Opaque types.** A value of an opaque logical type may be an index
  wherever a value of any other logical type may: a parameter, an earlier
  field, an earlier part of a tuple, or an immutable local
  (`types.param.index`). A program can build a value of its own opaque type
  in the module that sees its fields, so `Key { n: 0 }` can be returned as
  a key. It cannot build a `Lifetime`, so outside `std` a function that
  returns one got it from a parameter or a call.
- **Implementations.** An implementation's method has the parts its trait
  declares, in the same order. It may give them, and its logical
  parameters, names of its own, which stand for the trait's by position and
  all at once, so an implementation may also swap two of them: `-> (v: Nat, x: View<v>)` for the trait's
  `-> (k: Self::Key, x: Self::Inside<k>)`. With `type Key = Nat`, `enter` is written
  `-> (k: Nat, x: u32)` and returns `(0, self.n)`:

  ```
  impl Scope for Counter {
      type Key = Nat;
      type Inside<k: Nat> = u32;
      type Held<k: Nat> = ();
      logic fn entered<k: Nat>(s: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === s.n }
      fn enter(&self) -> (k: Nat, x: u32) gives((), @(x === self.n)) { (0, self.n) }
      fn exit<k: Nat>(&self) needs(()) {}
  }
  ```
- **Permissions.** At a return, each permission in `gives` is found by its
  exact type with the named results replaced by the values returned
  (`fn.contract.return`). In `(k, r)` above, `gives(Alive<j>)` would look
  for `Alive<k>`, and reject the return (P0224) when none is held.
- **Leaving a block.** A value whose type names the key of a `using` block
  stays in the block (`ops.using.key`). The dependent tuple `(k, r)` does not
  name it: its type says that there is some key, and `r` is at that one. So
  it may leave, directly or through a function such as `rename`. What the
  block holds at the key, `Alive<k>` or a scope's `Held<k>`, does not leave
  with it, since only `exit` takes it. A reference that left is then one
  that nothing can read.
- **What `gives` names.** A permission or a fact names the parts of the
  call's result. A caller that uses them takes the tuple apart at the call,
  `let (k, r) = m.mint();`. Taking apart a tuple kept whole,
  `let t = m.mint(); let (k, r) = t;`, gives new names, which the
  permission does not mention.
- **Function pointers.** A function with a logical result has no pointer
  (P0226), as one with a `gives` block has none.
- **Accessors.** A function returns values or places, never both
  (`fn.accessor.one`), so an accessor has no logical result (P0211).
- **Scopes.** Nothing is added for them. `enter` returns the pair of the key
  and what is inside, and RFC 0087 says how a `using` block takes it. A
  program's own scope may have a key of any logical type, `()`, `Nat`, a
  struct or a tuple included. A scope cannot be built by entering another
  inside its own `enter`, since only `using` calls `enter` and `exit`
  (`ops.using.only`): the inner permission would leave the block that must
  end it. Nested blocks, or a tuple of scopes, do that work.
- **Names.** In `impl<n: Nat> Keep for Store<n>`, the index `n` is not the
  `n` that `Keep` may bind in `fn keep<n: Nat>`. A type at the first is
  another type than one at the second, in the implementation and at every
  call. Signatures are instantiated so that no name put in is captured, and
  the elaborator gives the binders of one Core signature names apart.
- **Core.** Core keeps logical results apart from the run-time result: a
  call binds them, and `return (o; t..)` gives a term for each. The first
  parts of a result list become Core's logical results: the longest run of
  parts whose type is logical and is neither a permission nor a proof, the
  last part always excepted. An
  implementation's method has as many as its trait's declaration, so a
  caller that knows only `S: Scope` and one that knows the implementation
  see one Core signature. Core requires logical results to come before the
  other `gives` entries, none to be a permission, and an accessor to have
  none.

Unchanged: logic functions, whose results are all logical; closures and
function pointer types, whose results are not named.

## Rules

| Rule | Examples |
|---|---|
| `fn.result.logical` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-as-tuple.accept.prvb`, `litmus/fn-result/key-bound-by-tuple.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-per-arm.accept.prvb`, `litmus/fn-result/key-not-in-type.accept.prvb`, `litmus/fn-result/key-of-own-type.accept.prvb`, `litmus/fn-result/key-of-member.accept.prvb`, `litmus/fn-result/key-own-names.accept.prvb`, `litmus/fn-result/key-swapped-names.accept.prvb`, `litmus/fn-result/key-leaves-block.accept.prvb`, `litmus/fn-result/scope-own-key.accept.prvb`, `litmus/fn-result/scope-mut-own-key.accept.prvb`, `litmus/fn-result/key-swapped-names.reject.prvb`, `litmus/fn-result/key-function-pointer.reject.prvb`, `litmus/fn-result/key-beside-place.reject.prvb`, `litmus/fn-result/key-left-out.reject.prvb`, `litmus/fn-result/key-of-member-left-out.reject.prvb`, `litmus/fn-result/key-of-other-call.reject.prvb` |
| `fn.contract.return` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-per-arm.accept.prvb`, `litmus/fn-result/key-gives-not-held.reject.prvb`, `litmus/fn-result/key-leaves-block.reject.prvb`, `litmus/fn-result/scope-own-false-fact.reject.prvb` |
| `core.check.call` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-bound-by-tuple.accept.prvb` |
| `core.check.enter.pinned` | `litmus/fn-result/scope-own-key.accept.prvb` |
| `core.check.return` | `litmus/fn-result/key-from-tail-call.accept.prvb`, `litmus/fn-result/key-of-later-call.accept.prvb`, `litmus/fn-result/key-as-tuple.accept.prvb`, `litmus/fn-result/key-not-in-type.accept.prvb`, `litmus/fn-result/key-of-member.accept.prvb`, `litmus/fn-result/key-of-other-call.reject.prvb` |
| `core.check.trait` | `litmus/fn-result/key-of-member.accept.prvb`, `litmus/fn-result/key-own-names.accept.prvb`, `litmus/fn-result/key-swapped-names.accept.prvb`, `litmus/fn-result/key-swapped-names.reject.prvb`, `litmus/fn-result/key-of-member-left-out.reject.prvb`, `litmus/fn-result/index-own-names.accept.prvb`, `litmus/fn-result/index-own-names.reject.prvb` |
| `core.syntax.functions` | `litmus/fn-result/index-own-names.accept.prvb`, `litmus/fn-result/index-own-names.reject.prvb` |

The Core conditions (logical results first, none a permission, none for an
accessor, each name bound once) have no source example: they describe programs that elaboration
does not produce. The same holds of passing a value other than the pinned one
to `exit` (`core.check.enter.pinned`). The Lean kernel cases test them on Core
programs.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A named result has one meaning. An implementation's method has its trait's parts |
| Contracts, logic and proofs | `gives` may name every result, in every function |
| Ownership and permissions | A permission given back is found by exact type with the returned values in place. A loan's key could now be returned by `std::lifetime` itself (issue L4) |
| Erasure and runtime behavior | None: logical parts are erased, and the run-time result is the other parts |
| Modules, compilation and caching | None |
| C interoperability | None: a function with logical results is not callable from C, as today |
| Diagnostics | A body that leaves a part out gets the ordinary tuple mismatch (P0200). P0224 for a permission not held |
| Trust model and Lean model | Core's return rule is in the Lean model already. The Lean type reference drops the same exception |

## Alternatives

- **Logical results only on trusted functions.** Every wrapper becomes
  trusted or is not written. Rejected by the owner (L1).
- **A separate notion of a "key".** An earlier draft made some result
  types (`Lifetime`, `AllocId`, a trait's `Self::Key`) binders outside the
  result, with a body allowed to return the value alone when its type names
  them. It needed a definition of which types are keys, a rule for
  inferring keys from a value, one for members of traits, and gave a caller
  no way to name a key. The dependent tuple needs none of these.
- **Return the value alone when its type fixes the key.** It saves writing
  `(k, r)` for `r`, and costs a second form with its own inference. It can
  be added later without breaking programs.

## Prior art

Lean and Coq return dependent pairs whose second component's type names
the first (`Σ k, Ref k T`), and take them apart by pattern. Rust's
`for<'a>` and `std::thread::scope` hand a fresh lifetime to a closure
instead of returning it.

## Unresolved questions

None. The issue records the choices L2 to L6.

A fresh reviewer read the draft on 2026-12-23 and tried about 75 programs
against the build. None that is unsound was accepted. Its findings are
answered above: what may leave a block, the Core split of a result list,
pointers, accessors, and the names an implementation chooses. Two forms the
rules accept are not built yet and stop with "not supported": a run-time
result part that a later part's type names, and a named logical part after a
run-time one that no later part names. Neither occurs in a scope.

Implementation sequence: one build PR on RFC 0087's build. The type checker
and the Lean reference drop the exception, elaboration names a call's own
results in the types of what it gives, then scopes with keys
of any type, tuples of them and scopes declared in another package are
tested on every backend.
