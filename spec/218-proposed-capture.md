# 218. Capture and method lookup in logic

**Draft [RFC 0246](../design/rfcs/0246-logic-method-order.md) proposes
these revisions to [RFC 0218](../design/rfcs/0218-a-name-in-logic-is-its-model.md).
RFC 0218 remains in force pending a decision.**

## Capture

r[logic.capture.written]
A name for a runtime place reads its model, except as the receiver of a
dot call governed by `logic.method.lookup`. Outside that receiver, the
expected type never chooses the capture. This includes arguments (even
the first argument of `T::m(x)`), fields, variant parts, typed bindings,
results and both sides of `===`. Where a snapshot is required, a plain
name is rejected with a suggestion to wrap it in `snap!(..)`.
If the model and snapshot are the same type, either spelling supplies
that type. A logical value keeps its type.

## Method calls

r[logic.method.lookup]
For a runtime place `x: T`, look up a dot call in the order below.
Only accessible, in-scope logic methods are candidates. A model receiver
is written `self: ModelOf<Self>`, or simply `self` where
`logic.fn.signature` permits it. A snapshot receiver is `self: Snap<Self>`.
Search inherent and trait methods on `T`, using the declared bounds for
a type parameter. Filter by receiver form before resolving precedence
and ambiguity (`mod.method.outside`, `mod.method.clash`). Search the last
column only if the first search has no candidate. Capture the model for a
model receiver and the snapshot for a snapshot receiver at the indicated
time.

| Receiver | Time | First search on T | Fallback |
|---|---|---|---|
| `x` | current | model and snapshot together | methods of `ModelOf<T>` |
| `model!(x)` | current | model only | methods of `ModelOf<T>` |
| `final!(x)` | exit | model and snapshot together | methods of `ModelOf<T>` |
| `model!(final!(x))` | exit | model only | methods of `ModelOf<T>` |
| `snap!(x)` | current | snapshot only | compiler-provided methods of `Snap<T>` |
| `snap!(final!(x))` | exit | snapshot only | compiler-provided methods of `Snap<T>` |

Current means entry in a `needs` block. Exit is when the exclusive borrow
ends. Fallback passes the indicated logical value. Runtime methods never
participate. A snapshot candidate on `T` stops `x.m()` from reaching the
model's `m`, even if the first search is ambiguous or the call fails to
typecheck. When only the other explicit form would work, the diagnostic
says which form to write.

With one candidate of each form on `T`, an inherent method beats a trait
method in either direction. Two distinct traits make `x.m()` ambiguous.
In both cases `model!(x).m()` selects the model receiver on `T` and
`snap!(x).m()` selects the snapshot receiver on `T`.

An already logical value supplies itself. A value of type `Snap<T>`,
including a snapshot receiver, uses the snapshot row. Bare `self` on a
logical type is a value of that type.

**Open choice G, draft recommendation G1.** For `self: ModelOf<Self>`,
`self.m()` searches model receivers on `Self` first, then methods of its
model, as in the explicit model row. No runtime place remains to capture.
If the only `m` on `Self` takes a snapshot and the model has an `m`,
`self.m()` calls the model's method. If neither search succeeds, reject
the call. An ordinary parameter of the model type has only that type's
methods.
