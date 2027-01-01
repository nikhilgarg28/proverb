# RFC 0246: Look for a logic method on the runtime type first

- **Status:** draft
- **Issue:** issues/logic-method-order.md
- **Supersedes:** none

## Summary

For `x: T`, let `x.m()` call a logic method on `T` even when it takes a
snapshot. Capture what that method declares. Ordinary arguments stay
explicit. This revises [RFC 0218](0218-a-name-in-logic-is-its-model.md)
and reverses [C2](../../issues/capture-in-logic.md). Acceptance would
authorize the build below.

## Motivation

```proverb-loose
trait Read { logic fn read(self: Snap<Self>) -> Nat; }
impl Read for Meter { logic fn read(self: Snap<Self>) -> Nat { 1 } }
impl View { logic fn read(self) -> Nat { 2 } }  // Meter's model is View

fn generic<T: Read>(x: &T) needs(@(x.read() === 1)) {}
fn concrete(x: &Meter) needs(@(x.read() === 1)) {}
```

Today the first call gets P0200 and the second calls View's method.
The draft makes both call the method promised by `Read`.

## Design

Search both receiver forms on the runtime type together. An inherent
method wins over a trait method. Two distinct traits with one method
each are ambiguous. Use `snap!(x).read()` or `model!(x).read()` to select
one form. Only an empty search permits fallback. In the example,
`model!(x).read()` still calls View's method. The [six forms](../../spec/218-proposed-capture.md#method-calls)
apply the same order at entry and exit.

**Cost.** A reader must again look at the declaration to know whether
`x.read()` observes a model or a snapshot. RFC 0218 sought to avoid that
cost. A dot call already requires finding a method on the receiver's
type. Its declaration can choose how to receive that value. An ordinary
argument does not select a method on its own type, so `take(x)` still passes the model.

### Migration

**Required.** No edits in std. A compiler trace found no call changing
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

**Decided example.** `litmus/logic-capture/receiver-not-switched.reject.prvb`
would become accepted under A1. Preserve it pending Nikhil's decision.
Changing it requires `expectation-change`.

## Rules

| Rule | Examples |
|---|---|
| `logic.method.lookup` | `litmus/logic-capture/type-before-view.accept.prvb`, `litmus/logic-capture/inherent-snapshot-first.accept.prvb`, `litmus/logic-capture/two-forms.accept.prvb`, `litmus/logic-capture/two-forms.reject.prvb`, `litmus/logic-capture/receiver-and-argument.accept.prvb` |
| `logic.capture.written` | `litmus/logic-capture/receiver-and-argument.accept.prvb`, `litmus/logic-capture/receiver-and-argument.reject.prvb`, `litmus/logic-capture/type-before-view.accept.prvb` |
| `logic.capture` | `litmus/logic-capture/receiver-and-argument.accept.prvb`, `litmus/logic-capture/receiver-and-argument.reject.prvb` |
| `logic.fn.signature` | `litmus/logic-capture/receiver-and-argument.accept.prvb`, `litmus/logic-capture/receiver-and-argument.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Bounds supply methods in generic code. Signatures stay the same. |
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

Nikhil chose A1 and B1. [C through E](../../issues/logic-method-order.md)
remain open and block acceptance. The draft recommends C1, D1 and E1.
After acceptance, update the
Lean reference first, then the compiler. Compare the affected programs,
check the selected methods and diagnostics, and repeat the std audit.
The current compiler was probed. The proposed behavior is unbuilt.
