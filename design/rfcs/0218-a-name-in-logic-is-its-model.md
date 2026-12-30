# RFC 0218: a name in logic is its model

- **Status:** accepted
- **Issue:** issues/capture-in-logic.md
- **Supersedes:** none

## Summary

In logical code a name means the model of its value, everywhere. Only `snap!` asks for the snapshot. Today the type that a parameter or a receiver expects can switch a
name to its snapshot without a word at the call. A method call also finds the model's methods, so `v.len()` works on a `Vec`.

This changes two sentences of `logic.fn.signature`, part of decision D22 of [RFC 0080](0080-permissions-as-structs.md). Accepting it authorizes the build below. Nothing is built.

## Motivation

```proverb-loose
logic fn on(f: Snap<Flag>) -> Prop { f.on == true }

fn check(f: &Flag)
    needs(@(on(f)))         // today: the snapshot of f, chosen by the type of `on`
{}
```

The reader must look up `on` to know what the proposition is about. The same holds for `f.is_on()`, where the receiver's declaration decides, and for a field of a logical
struct literal. Method lookup adds a second surprise:

```proverb-loose
fn push_all(v: &mut Vec<u32, Malloc>) needs(@(v.len() < 100))   // P0230: `len` is a runtime function
```

`v` is read as its model here, a `List`, but `len` is looked for on `Vec`. Today one writes `len(model!(v))`.

## Design

```proverb-loose
needs(@(on(snap!(f))))          // was: on(f)
needs(@(snap!(f).is_on()))      // was: f.is_on()
needs(@(v.len() < 100))         // now accepted: List's `len`
```

**Capture** (`logic.capture.written`). What is written decides. A plain name is the model. `snap!(x)` is the snapshot. `final!(x)` is unchanged. Where a snapshot is
expected and a plain name is written, the program is rejected with a fix that adds `snap!`. Where the two types are the same, as for `bool`, nothing changes.
A value that is already logical, such as a parameter `s: Snap<T>` of a logic fn, is itself, as today.

**Method calls** (`logic.method.lookup`). Only logic fns are candidates. First the methods of the written type that take what is written, then the methods of the model.
A runtime method of the same name no longer hides the model's method. A value that is already a snapshot keeps finding `T`'s snapshot methods. Where the type has
a snapshot method `m` and the model has an `m` too, what is written decides: `x.m()` is the model's and `snap!(x).m()` the snapshot's. A generic call `snap!(x).m()` finds the trait's method, which today is refused (P0203).

A method declared on a type with a declared model, with bare `self`, stays a method of that type: `impl Vec { logic fn total(self) }` is found by `v.total()`, and `self` is a `List`
inside it. The `List` does not gain the method.

**For the standard library.** `List` gets a method `len`, the same value as the function `len`.

**Migration.** The change and the edits land together: std, foundation and the examples are fixed in the build, and there is no period in which both forms are accepted.
A trial that logged each silent switch found about 600 places in std, most of them receivers: `self.slot()` becomes `snap!(self).slot()`, `g.slots()` becomes `snap!(g).slots()`,
and `s.bytes()` becomes `snap!(s).bytes()`. In a sample of 240 litmus programs 3 had one. That count is low: checking stops at a program's first error.
**Calls that change meaning.** Today `x.m()` calls the type's method `m` even where that method takes a snapshot. Where the model has an `m` too, the same text
now calls the model's, with no error. No call in std, foundation or the examples does this: a search by method name found none where a type's snapshot
method and its model's method share a name. `List::len` is new and no snapshot method is named `len`. The build checks this again with the compiler and names
each such call in its pull request. A program outside the repository that has one changes meaning; the owner chose this on 2026-12-30.

Decided examples that rely on the switch, such as `litmus/perm-struct/logic-typed-receiver.accept.prvb`, change with the owner's `expectation-change` label.

## Rules

The proposed text is in [chapter 218](../../spec/218-proposed-capture.md).

| Rule | Examples |
|---|---|
| `logic.capture.written` | `litmus/logic-capture/explicit-snapshot.accept.prvb`, `litmus/logic-capture/receiver-not-switched.reject.prvb`, `litmus/logic-capture/argument-not-switched.reject.prvb`, `litmus/logic-capture/field-not-switched.reject.prvb`, `litmus/logic-capture/comparison-not-switched.reject.prvb` |
| `logic.method.lookup` | `litmus/logic-capture/model-method.accept.prvb`, `litmus/logic-capture/generic-method.accept.prvb`, `litmus/logic-capture/model-method-hidden.reject.prvb`, `litmus/logic-capture/receiver-not-switched.reject.prvb`, `litmus/logic-capture/snapshot-value-methods.accept.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Signatures are unchanged. Only what a call site accepts changes. |
| Contracts, logic and proofs | What could be said before can still be said, written out. One kind of call now finds another method (see Migration). Proof search is unchanged. |
| Ownership and permissions | None. Capture never yields a permission (`logic.capture.perm`). |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | Method lookup in logic reads the model type's implementations too. |
| C interoperability | None. |
| Diagnostics | A mismatch of a model and a snapshot, and a missing method, name the form to write. |
| Trust model and Lean model | The core receives the same captured terms, so trust is unchanged. The Lean model of type checking changes first. |

## Alternatives

- **Keep the switch** and only add the model's methods to lookup. It fixes `v.len()` and keeps 600 short lines. A reader still needs the callee's signature to know what a proposition says.
- **Look at the model's type only.** Simpler to say, but trait methods and type parameters are implemented on `T`, not on its model, so none of them could be called with dot syntax.
- **No logic functions on runtime types.** Trait members such as `same` need them.
- **Switch for receivers only.** Removes most of the migration and keeps two rules.

## Prior art

Verus reads a runtime value in specifications through an explicit view, `v@`. Creusot writes `@v` for the model of a program value. Both make the choice visible where the value is used.

## Unresolved questions

None. The owner's choices are in [the issue](../../issues/capture-in-logic.md).

**Build order**, once accepted: the Lean model of type checking; lookup in the compiler (the model's methods, and `snap!(x).m()` on a type parameter); `List::len`;
the edits to std, foundation and examples; then the rejection, with its message and fix. Each step is checked by the Lean comparison and the suites. None has run.
