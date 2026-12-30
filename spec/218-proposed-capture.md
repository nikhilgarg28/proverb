# 218. Proposed: a name in logic is its model

[RFC 0218](../design/rfcs/0218-a-name-in-logic-is-its-model.md) proposes this
chapter. Nothing here binds until it is accepted.

## Capture

r[logic.capture.written]
In logical code, what is written decides what is captured. The name of a
runtime place reads the model of its value, and only `snap!` asks for the
snapshot (`logic.capture`, whose table of forms stays). The type that a
parameter, a receiver, a field or any other position expects never changes
this, in any position: an argument, a receiver, a field, a variant's part,
a `let` with a written type, a result, or the other side of `===`. Where a
`Snap<T>` is expected and a name is written without `snap!`, the program is
rejected. The message offers `snap!(..)` around the name. Where the model of
`T` and `Snap<T>` are one type, as for `bool` and for a logical type
(`types.logical.snapshot`), the two forms are the same and both are
accepted.

| Written | Where a `ModelOf<T>` is expected | Where a `Snap<T>` is expected |
|---|---|---|
| `x`, `model!(x)`, `final!(x)` | accepted | rejected, unless the two types are one |
| `snap!(x)`, `snap!(final!(x))` | rejected, unless the two types are one | accepted |

A value that is already logical keeps its type: a parameter `s: Snap<T>` is
a snapshot wherever it is named.

## Method calls

r[logic.method.lookup]
In logical code, `x.m(..)` on a runtime place `x` looks for a logic fn `m`.
Runtime functions are not candidates. `model!(x).m` and `final!(x).m` are
looked up as `x.m` is, and `snap!(final!(x)).m` as `snap!(x).m` is. Two
places are searched in order, and the first that has a candidate decides:

1. The methods of the type of `x`, its own and those of traits
   (`mod.method.outside`, `mod.method.clash`), whose receiver takes what is
   written: `self` or `self: ModelOf<Self>` for `x`, and `self: Snap<Self>`
   for `snap!(x)`.
2. The methods of the type of the value that was read: the model for `x`,
   and `Snap<T>` for `snap!(x)`, which has only what the compiler gives a
   snapshot.

A value of a type parameter is searched through its bounds in the first
place, so `snap!(x).m()` finds a method of a bound that takes
`self: Snap<Self>`.

A value that is already a snapshot, such as a parameter or a field of type
`Snap<T>`, or `self` in a method that takes `self: Snap<Self>`, is searched
as `snap!(..)` of a `T` is. This rule doesn't change what any other logical
value finds: `self` in a method with bare `self` keeps the methods of
`Self`.

`x.m()` is rejected when `m` of the type of `x` takes a snapshot and only
the model has a method `m` that takes `x`. The message asks for
`snap!(x).m()`, or for the model's method by its path, as `List::m(x)`, so
a call never changes to another method without a word. When neither place
has a candidate and the type has an `m` that takes the other form, the
message says which form to write.

## Changes to accepted rules

| Rule | Change |
|---|---|
| `logic.capture` | "Where logical code names a runtime place, it reads the model" holds in every position (`logic.capture.written`). |
| `logic.fn.signature` | The two sentences from "A call in logical code captures a runtime receiver or argument as its parameter's type asks" to "compares snapshots" become: "A call in logical code passes what is written (`logic.capture.written`), so `x.len()` reads the model of `x` and `T::same(snap!(x), snap!(y))` compares snapshots." |
