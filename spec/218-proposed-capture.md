# 218. Proposed: a name in logic is its model

[RFC 0218](../design/rfcs/0218-a-name-in-logic-is-its-model.md) proposes this
chapter. Nothing here binds until it is accepted.

## Capture

r[logic.capture.written]
In logical code, what is written decides what is captured. The name of a
runtime place reads the model of its value, and only `snap!` asks for the
snapshot (`logic.capture`, whose table of forms stays). The type that a
parameter, a receiver, a field or any other position expects never changes
this. Where a `Snap<T>` is expected and a name is written without `snap!`,
the program is rejected, unless the model of `T` and `Snap<T>` are the same
type, as for `bool`. The message offers `snap!(..)` around the name.

| Written | Where a `ModelOf<T>` is expected | Where a `Snap<T>` is expected |
|---|---|---|
| `x` | accepted | rejected |
| `snap!(x)` | rejected | accepted |

## Method calls

r[logic.method.lookup]
In logical code, `x.m(..)` looks for a logic fn `m`. Runtime functions are
not candidates. Two places are searched in order, and the first that has a
candidate decides:

1. The methods of the type that `x` is written with, its own and those of
   traits (`mod.method.outside`, `mod.method.clash`), whose receiver takes
   what is written: `self` or `self: ModelOf<Self>` for `x`, and
   `self: Snap<Self>` for `snap!(x)`.
2. The methods of the type of the value that was read: the model for `x`.

A snapshot has no methods of its own (`types.logical.snapshot.closed`), so
for `snap!(x)` only the first place exists. A value of a type parameter `T`
is searched through the bounds on `T` in the first place, so `snap!(x).m()`
finds a method of a bound that takes `self: Snap<Self>`. When neither place
has a candidate, and the first has a method `m` that takes the other form,
the message says which form to write.

## Changes to accepted rules

| Rule | Change |
|---|---|
| `logic.capture` | "Where logical code names a runtime place, it reads the model" holds in every position (`logic.capture.written`). |
| `logic.fn.signature` | The two sentences from "A call in logical code captures a runtime receiver or argument as its parameter's type asks" to "compares snapshots" become: "A call in logical code passes what is written (`logic.capture.written`), so `x.len()` reads the model of `x` and `T::same(snap!(x), snap!(y))` compares snapshots." |
