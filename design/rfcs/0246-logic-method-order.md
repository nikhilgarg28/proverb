# RFC 0246: Look for a logic method on the runtime type first

- **Status:** accepted
- **Issue:** issues/logic-method-order.md
- **Supersedes:** none

## Summary

For `x: T`, let `x.m()` call a logic method on `T` even when it takes a
snapshot. Capture what that method declares. Ordinary arguments stay
explicit. Write the receiver type unless `Self` is known to be logical.
This revises [RFC 0080 D22](0080-permissions-as-structs.md) on bare `self`
and [RFC 0218](0218-a-name-in-logic-is-its-model.md), reversing [C2](../../issues/capture-in-logic.md). Nikhil accepted this RFC on 2027-01-01.

## Motivation

```proverb-loose
trait Read { logic fn read(self: Snap<Self>) -> Nat; }
impl Read for Meter { logic fn read(self: Snap<Self>) -> Nat { 1 } }
impl View { logic fn read(self) -> Nat { 2 } }  // Meter's model is View

fn generic<T: Read>(x: &T) needs(@(x.read() === 1)) {}
fn concrete(x: &Meter) needs(@(x.read() === 1)) {}
```

Under RFC 0218 the first call gets P0200 and the second calls View's method.
RFC 0246 makes both call the method promised by `Read`.

## Design

Search both receiver forms on the runtime type together. An inherent
method wins over a trait method. Two distinct traits with one method
each are ambiguous. Use `snap!(x).read()` or `model!(x).read()` to select
one form. Only an empty search permits fallback. In the example,
`model!(x).read()` still calls View's method. The [six forms](../../spec/218-proposed-capture.md#method-calls)
apply the same order at entry and exit.

**Declarations (F).** On a runtime type, write `self: ModelOf<Self>` or
`self: Snap<Self>`. Bare `self` stays on logical types. A trait must have
`Logical` as a direct or inherited supertrait to allow it, as in
`trait Read: Logical`. A generic impl needs a header that establishes
the implementing type is logical. The diagnostic is

```text
error[P0269]: write the receiver type of this logic fn
help: write `self: ModelOf<Self>` for the model or `self: Snap<Self>` for the snapshot
```

**Inside a model method (G2).** With `self: ModelOf<Self>`, `self` is
an ordinary value of the model type. If Meter's model is View,
`self.read()` searches View alone. When only Meter has a method taking
the model, the diagnostic suggests `Meter::read(self)`.

**Cost.** A reader must again look at the declaration to know whether
`x.read()` observes a model or a snapshot. RFC 0218 sought to avoid that
cost. A dot call already requires finding a method on the receiver's
type. Its declaration can choose how to receive that value. An ordinary
argument does not select a method on its own type, so `take(x)` still passes the model.

### Migration

**Required in the build PR.** Write model receivers on seven methods.
In foundation these are `Ptr::{loc, block_addr, addr}`,
`Option<Ptr<T>>::addr` and `Tagged::{ptr, tag}`. In std it is
`Foreign::value`. No example declaration needs rewriting. The 34 methods
on logical types keep bare `self`. No trait in these sources needs edits.
Update the examples in diagnostics P0258 and P0269 with the build.

**Sibling calls.** When making a model receiver explicit, qualify calls
to sibling methods that the model type does not supply, or that would
otherwise change target. No call in std or foundation needs this edit.
The only sibling calls in the seven bodies are on `Ptr`, its own model.

```proverb-loose
trait Read {
    logic fn other(self: ModelOf<Self>) -> Nat;
    logic fn summary(self: ModelOf<Self>) -> Nat { Self::other(self) }
}
```

**Calls.** A compiler trace found no call changing
target in std, foundation or the examples it reached. Outside the
repository, write `model!(x).read()` to retain the old model fallback
where a plain call would silently change meaning.

**Coverage.** In the one-file trace, 20 of 23 example files failed
resolution or typing. Separate manifest checks passed for both libraries.
Test discovery covered all ten iterator test files (150 tests).
In code-organization, the unit and integration targets both failed with
P0224 at an `assert` missing `Abort`. These checks did not trace dispatch.

**Optional.** In std, 696 calls on current places could drop `snap!`.
D1 brings this to 700 by including four calls to `slot` and `slots` on
`final!(self)` in the heap declarations and implementations.

**Decided examples.** Nikhil approved these changes for the build PR with `expectation-change`.

- `litmus/logic-capture/receiver-not-switched.reject.prvb` becomes accepted under A1.
- `litmus/ops-union/union-known-variant.accept.prvb` needs a written receiver on `Slot::is_full`.
- `litmus-packages/module-specs/member-lookup-through-implementation-import.reject.json` needs written receivers on `Rank::rank` and its `u32` implementation to keep the scope error isolated.

## Rules

| Rule | Examples |
|---|---|
| `logic.method.lookup` | `litmus/logic-capture/model-self-over-snapshot.accept.prvb`, `litmus/logic-capture/model-self-over-model.accept.prvb`, `litmus/logic-capture/model-self-over-model.reject.prvb`, `litmus/logic-capture/type-before-view.accept.prvb`, `litmus/logic-capture/inherent-snapshot-first.accept.prvb`, `litmus/logic-capture/two-forms.accept.prvb`, `litmus/logic-capture/two-forms.reject.prvb`, `litmus/logic-capture/receiver-and-argument.accept.prvb` |
| `logic.capture.written` | `litmus/logic-capture/receiver-and-argument.accept.prvb`, `litmus/logic-capture/receiver-and-argument.reject.prvb`, `litmus/logic-capture/type-before-view.accept.prvb` |
| `logic.capture` | `litmus/logic-capture/receiver-and-argument.accept.prvb`, `litmus/logic-capture/receiver-and-argument.reject.prvb` |
| `logic.fn.signature` | `litmus/logic-capture/runtime-receiver.accept.prvb`, `litmus/logic-capture/runtime-receiver.reject.prvb`, `litmus/logic-capture/trait-receiver.accept.prvb`, `litmus/logic-capture/trait-receiver.reject.prvb`, `litmus/logic-capture/logical-trait-receiver.accept.prvb`, `litmus/logic-capture/logical-receiver.accept.prvb`, `litmus/logic-capture/logical-receiver.reject.prvb`, `litmus/logic-capture/receiver-and-argument.accept.prvb`, `litmus/logic-capture/receiver-and-argument.reject.prvb` |

## Reworded rules

Only the example signatures for `Tagged`, `Foreign` and `Address` change.

| Rule |
|---|
| `ptr.tag` |
| `foreign.own` |
| `core.asm.addr` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Bounds supply methods in generic code. Written receiver types expose the chosen capture. |
| Blanket implementations ([draft RFC 0244](https://github.com/nikhilgarg28/proverb/pull/1322)) | On every covered type, an in-scope trait's blanket snapshot method participates in the first search and blocks a same-named model method. |
| Contracts, logic and proofs | The selected call can change the proposition. Already logical `self` supplies only the value it holds. |
| Ownership and permissions | Captures yield no permissions. |
| Erasure and runtime behavior | Unchanged. |
| Modules, compilation and caching | Keep scope rules. Track both receiver forms when reusing lookup results. |
| C interoperability | Unchanged. |
| Diagnostics | Suggest explicit forms for ambiguity. Keep the snapshot fix for arguments. |
| Trust model and Lean model | Change surface type checking. No new core terms or trust. |

No prelude trait or universally derived trait (`Coerce`, `Common`,
`Lend`, `LendMut`) declares such a receiver today. `Model::model` takes
a snapshot argument. `State::holds` and `State::stake` take snapshot
receivers, but `State` is in neither group.

## Alternatives

Keeping RFC 0218 preserves visible capture and the split above. Rejecting
both calls with a `snap!` fix removes the split but makes a method promised
by a bound unavailable on a plain receiver.

## Prior art

[Rust method calls](https://doc.rust-lang.org/reference/expressions/method-call-expr.html)
can borrow automatically for `x.m()` when the method takes `&self`.
Passing the same owned value to a function expecting a reference takes
`f(&x)`. Here the adjustment chooses a logical observation.

## Unresolved questions

None. [The decision issue](../../issues/logic-method-order.md) records
A1, B1, C1, D1, E1, F and G2. Implement the Lean reference first, then
the compiler. Compare the affected programs, check lookup and diagnostics,
and repeat the library audit.
