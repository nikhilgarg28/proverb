# 243. Proposed: functions in constants (RFC 0243)

**The rules in this chapter are from [RFC 0243](../design/rfcs/0243-const-fn.md), which is a draft.**
Rules marked "revised" add to their namesakes in chapters [3](03-values-and-places.md),
[128](128-proposed-static-mut.md), [134](134-proposed-threads.md), [138](138-proposed-constants.md) and
[222](222-proposed-repeated-variants.md), which keep their text until the build.

## The mark

r[const.fn]
`const fn` declares a function that may also run while the program is compiled. `const` stands after the
visibility and after `trusted "..."`, as in `pub const fn new(..)`. Apart from what this rule says it is an
ordinary function: it is checked as one, has a contract as one, and can be called when the program runs.

Each call in its body, in every branch, is one of these:

- a call of a `const fn`;
- an operation that the compiler supplies for constants (`const.eval.supplied`);
- a call that is erased, such as one of a logic function or of a function with `#[attr(Erase)]` (`fn.erase`).

What an operator, a `for`, an index or the end of a value's life calls counts as written. So the body calls no
method of a trait, no closure and no function pointer, and it drops no value whose drop runs code or, for a type
parameter, might. It takes no atomic step, names no shared static and contains no assembly.

A function of a trait or of an implementation of a trait, a `logic fn` and an `extern fn` can't be `const`. A
function without a body can only in std, where the compiler supplies what it does.

The mark is part of the signature. What calls the function relies on it, and no check of another function looks
at the body.

## Calls in constants

r[const.fn.call]
`const.expr`, revised: a call of a `const fn` is a constant expression if its arguments are. Of permissions the
call gets `&Abort` and nothing else. So a function that needs a root, such as `&Globals` or `&Heap`, can't be
called there. Its proofs are found as in a function body.

A constant calls no function if it is declared in a trait, in an implementation with type or const parameters,
or in a `spec mod`. The type of a constant is `Literal`, as before, so no constant holds a cell.

r[const.fn.value]
The compiler runs the call for the target of the build. A constant then is its value, as if the value had been
written in place of the expression. A proof knows the value and nothing else: what the function's contract says
of its result isn't known of the constant.

If the value has a proof field, the compiler looks for the proof as for a `_`, with the value known. It is an
error if it finds none. It is also an error if the value has a logical field whose value isn't determined by a proof
field, or the address of anything but a static or a function. A null pointer and the pointer of an empty
container are no such addresses.

r[const.fn.bounds]
A constant expression is an error if running it

- aborts, or an operation in it has no result, as in `const.eval`;
- takes more than 10 million steps, more than 256 MiB or more than 512 nested calls;
- makes a NaN other than by a negation or `from_bits`;
- reaches code that a proof says can't be reached, which means that an assumption is false.

The error is at the constant and shows the calls that were in progress. The limits are counted in steps and not
in time, so they are the same on every machine.

r[const.fn.order]
`const.eval.order`, revised: a constant or static whose initializer calls a `const fn` also needs what the signature
and the *body* of that function name, and so on through the functions that the body calls. As before, it is an
error if a constant, a static or a type needs itself.

An array length, a count and a const argument may be computed by a function too, directly or through a
constant. That function then is checked before the declarations that need the length.

r[const.fn.dependents]
`mod.signature` and `mod.check`, revised: the value of a constant belongs to the signature of its module, also where a
function computes it. After an edit of a function that a constant calls, the constant is computed again. Code
that names the constant is checked again only if the value changed. For a static of `static.made` no other code is checked again
in either case.

## Statics

r[static.made]
The initializer of a static may call a `const fn` of any result type that the static may have (`static.class`,
`static.shared.class`), also as a part of a struct, a tuple, an enum or an array. If the type is `Literal` the static is
as a constant (`const.fn.value`). Otherwise the static is *made* by its initializer:

- It starts with the bytes that the call gives when the compiler runs it. No code runs for it before `main`.
- Each call stands for a run of its own. So each cell in it is a new one (`cell.id`), in each static, in each
  element of an array, and in each machine of a simulation.
- A proof knows only its type. This holds for its plain fields too.

The rule is the same for a `static mut` and for the content of a `ThreadLocal`. Atomics, locks, `Once` and
`Lazy` are made by their `new`, which is a `const fn`, and a type of one's own by any `const fn`. No type of std is an
exception here. `static.shared`, revised: a value of another type is not accepted in place of an atomic or a lock, as in
`static NEXT: Atomic<u64> = 0;`.

## Arrays

r[types.array.repeat.const]
`types.array.repeat`, revised: `[const { e }; N]` is accepted for an `e` of every type and for every `N`. `e` is a constant
expression. It names no variable and no type or const parameter, unless it calls no function. It is as if `e`
had been written `N` times: each element is made on its own, and nothing is copied.

If `e` calls no function, each element is known to have its value, at every index. Otherwise an element is only
known to have its type.

`const { .. }` is accepted nowhere else.

## The core

r[core.syntax.static.made]
The content of a static in the core (`core.syntax.decls`) is one of these:

```
c ::= t                                a constant term
    | S { c.. } | S::V(c..) | [c..]    a struct or tuple, a variant, an array
    | run f<a..> = d                   what a call of f returns, which is the data d
    | [c; n]                           n elements, each made from c on its own
d ::= number | bool | S { d.. } | S::V(d..) | [d..] | [d; n]
    | &static p | fn f<a..> | null | empty | absent
```

`f` has no parameters, its entries are at most `&Abort`, and it has one result, of the type of that part. `absent` stands
for each part that has no bytes. A static that has a `run` in it has no term: naming it gives a place of which only the type is known.

r[core.check.static.made]
The core checks `f` as any function, and that its result has the type of the part. It also checks that `d` has the
shape of that type:

- each number is in range, each variant exists, and each address is that of a static or function of the right type;
- `absent` stands exactly where there are no bytes;
- where a type with a proof field is given a proof for these data, the proof is checked.

It doesn't check that `f` returns `d`, or that `f` returns at all. That is trusted (`trusted.evaluator`).

r[core.check.array.made]
The core has one more array value:

```
f<a..> : () -> (r: T) gives(@(P(r)))      entries at most &Abort, no runtime parameters
----------------------------------------------------------------------------------------
[f<a..>(); n] : [T; n]     its content is a new list L with  len(L) = n  and  forall i < n, P(L[i])
```

At run time it is `n` calls of `f`, in order.
