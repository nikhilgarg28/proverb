# 243. Proposed: functions in constants (RFC 0243)

**The rules in this chapter are from [RFC 0243](../design/rfcs/0243-const-fn.md), which Nikhil
accepted on 2027-01-01. They are being built.**
Rules marked "revised" add to their namesakes in chapters [3](03-values-and-places.md),
[128](128-proposed-static-mut.md), [134](134-proposed-threads.md), [138](138-proposed-constants.md) and
[222](222-proposed-repeated-variants.md), which keep their text until the build. The chapter builds on
RFC 0241, by which a shared static is the value itself and not a handle to it.

## The mark

r[const.fn]
`const fn` declares a function that may also run while the program is compiled. `const` stands after the
visibility and after `trusted "..."`, as in `pub const fn new(..)`. Apart from what this rule says it is an
ordinary function: it is checked as one, has a contract as one, and can be called when the program runs.

Each call in its body, in every branch, is one of these:

- a call of a `const fn`;
- an operation that the compiler supplies for constants (`const.eval.supplied`);
- a call that is erased, such as one of a logic function or of a function with `#[attr(Erase)]` (`fn.erase`).

What an operator, a `for` or the end of a value's life calls counts as written. So the body runs no
method of a trait, no closure and no function pointer, and it drops no value whose drop runs code or, for a type
parameter, might. To index an array or a slice with an integer or a range is an operation that the compiler supplies, and so is
`abort()`. It uses no `assert!`, which can write a message.

The body takes no atomic step, contains no assembly, and names no static that is made (`static.made`). It turns no address into a
number and no number into an address, and compares no two addresses. No function of std that tells something of an address or of the machine that runs the program, such as
`has_avx2` (`asm.arch.has`), is a `const fn`.

A function of a trait or of an implementation of a trait, a `logic fn` and an `extern fn` can't be `const`. A function without a body can be `const` in std,
where the compiler supplies what it does, and in a `spec mod`, where the implementation has the body and repeats the mark, as
`mod.spec.restate` says of `trusted`.

The mark is part of the signature. What calls the function relies on it, and no check of another function looks
at the body.

## Calls in constants

r[const.fn.call]
`const.expr`, revised: a call of a `const fn` is a constant expression if its arguments are. Of permissions the
call gets `&Abort` and nothing else, also none that other calls find by themselves (`fn.contract.ambient`). So a function that needs a root, such as `&Globals` or `&Heap`, can't be
called there. The `&Alive` that a function with a reference in its signature borrows (`refs.alive`) is there too. Its proofs are found as in a function body.

A constant calls no function if it is declared in a trait, in an implementation with type or const parameters,
or in a `spec mod`. Neither does a constant expression that stands for a `Static<T>` (`types.static.form`), so a call in a function
body never turns into data by itself. The type of a constant is `Literal`, as before, so no constant holds a cell.

r[const.fn.value]
The compiler runs the call for the target of the build. A constant, or a plain static, then is its value, as if the value had been
written in place of the expression. A proof knows the value and nothing else: what the function's contract says
of its result isn't known of the constant.

If the value has a proof field, the compiler looks for the proof as for a `_`, with the value known. It is an
error if it finds none.

r[const.fn.bounds]
A constant expression is an error if running it

- aborts, or an operation in it has no result, as in `const.eval`;
- takes more than 10 million steps, more than 256 MiB, more than 512 nested calls, or more than 16,384 statements nested in one another, those of all nested calls together;
- computes a NaN other than by a negation or `from_bits`;
- reaches code that a proof says can't be reached, which means that an assumption is false.

The error is at the constant and shows the calls that were in progress. A step is a call, a turn of a loop, or a part of a
struct, an enum or an array that is copied. The limits are counted in steps and not
in time, so they are the same on every machine. They hold for each
constant expression by itself. `proverb check` runs every constant expression of the package, those of statics included, so
these errors don't wait for a build.

r[const.fn.order]
`const.eval.order`, revised: a constant or static whose initializer calls a `const fn` also needs what the signature
and the *body* of that function name, also in a proof that a `_` or an operator has found, and so on through the functions that the body calls. As before, it is an
error if a constant, a static or a type needs itself. This holds for the block of a repeated array too (`types.array.repeat.const`): it needs what its functions name, and no
function that it calls may need the function or static in which the block stands.
For the initializer of a static that is made, and for such a block, erased functions and proofs need what their bodies name too, and none of it may be a static that is made.
Here `g::<A>` and `g::<B>` count as one function, and a member for a type that isn't known as that member in every implementation.

An array length, a count and a const argument may be computed by a function too, directly or through a
constant. That function then is checked before the declarations that need the length.

r[const.fn.dependents]
`mod.signature` and `mod.check`, revised: the value of a constant belongs to the signature of its module, also where a
function computes it. So a signature that needs a computed array length is complete only when that function has been
checked and run, and an error in the function is an error for what needs the length. After an edit of a function that a constant calls, the constant is computed again. Code
that names the constant is checked again only if the value changed. For a static of `static.made` no other code is checked again
in either case, except for `core.check.run`, which looks at the functions that were edited.

## Statics

r[static.made]
A *shared static* is a static without `mut` whose type holds a cell (`cell.bytes`). A static without `mut` is a `ThreadLocal<T>`,
or shared, or else plain. A plain one has a `Literal` type and is as a constant (`const.fn.value`).

A shared static, a `static mut` and the `T` of a `ThreadLocal<T>` are *made* by their initializer. It may call a `const fn` of any result type
that the static may have (`static.shared.class`, `static.thread`), also as a part of a struct, a tuple, an enum or an array.

- The static starts with the bytes that the call gives when the compiler runs it. No code runs for it before `main`.
- Each call stands for a run of its own. So each cell in it is a new one (`cell.id`): in each static, in each
  element of an array, in each machine of a simulation, and in each thread's value of a `ThreadLocal`.
- A proof knows only the type, and nothing about two uses of the name (for a `static mut`, about its value at the start). This holds for plain fields too. The proofs and permissions in the value are
  those that the function returned.
- The value holds no address but that of a plain static or of a function. A null pointer, and the pointer of an empty container, aren't
  addresses in this sense.

`static.mut.init`, revised: the initializer of a `static mut` may call a `const fn`.

Atomics, locks, `Once` and `Lazy` are made by their `new`, which is a `const fn`, and a type of one's own by any `const fn`. No type has a form of its own, so
`static NEXT: Atomic<u64> = 0;` is an error, as any expression of another type is.

`static.thread` stays: a `ThreadLocal<T>` is written as a `T`. That `T` may be made by a call now, as in
`static SEEN: ThreadLocal<Atomic<u64>> = Atomic::new(0);`, or be a literal as before, as in `static DEPTH: ThreadLocal<u32> = 0;`.
`T` is a type that may be dropped without a permission.

## Arrays

r[types.array.repeat.const]
`types.array.repeat`, revised: `[const { e }; N]` is accepted for every `N`. `e` is a constant
expression and names no variable. Its type need not be `Copy`.

A call in a block inside `e` counts as a call in `e`.

If `e` calls a function or its type isn't `Literal`, no type and no const argument in it mentions a variable of any kind, also where it is inferred. A parameter with the bound `Closed` is a variable too.
Its value holds no address but that of a plain static or of a function, and the type of the value reaches no root permission. In logical code and in an erased function there is no such block.
In the initializer of a static, the limits on the type of that static apply too.
The compiler runs `e` once, also where the array stands in a function and where `N` is 0 or not known. So the limits and errors of
`const.fn.bounds` are those of `e` alone. The array has `N` copies of the bytes, but it is as if `e` had been run for each element: each
cell in it is a new one. In a function, and in a static that is made, an element is only known to have its type. A constant or a plain static has the value
that `const.fn.value` says.

If `e` calls no function and its type is `Literal`, it is as a constant. It may name parameters, and its operations are proved for all of their values, as in a constant of a generic `impl` (`const.impl`).
Each element is known to have its value, at every index.

`const { .. }` is accepted nowhere else.

## The core

r[core.syntax.static.made]
The content of a made static in the core (`core.syntax.decls`) is `run f = d`. It says that `f`, run by itself, returned the data `d`:

```
d ::= number | bool | char | S { d.. } | S::V(d..) | (d..) | [d..] | [d; n]
    | &static p | fn g<a..> | null | empty | unwritten | absent
```

`f` is a function that the compiler writes, with the whole initializer as its body. `p` is a place in a plain static.
`unwritten` stands for memory that the type allows to have no value yet, such as that of `MemBlock::UNINIT`, and `absent` for each part that has no bytes.
`S::V(d..)` names the variant also for a union, whose bytes don't tell it. A trait value is not among the data.

A shared static has no term, and no handle leads to it. Naming it needs `&Globals` and gives a place, whose snapshot is a new unknown value of its type at each use.
A `static mut` is used as before (`static.mut.handle`, `core.check.static-mut`).

r[core.check.run]
`run f<a..> = d` occurs in two places: as the content of a static that is made, and as the element of an array (`core.check.array.made`), which is the value of a statement
and not a term. It doesn't occur in an erased function, an erased member of a trait, or the function of a constant (`core.syntax.const.item`). The core accepts it only if `f` *stands on its own*:

1. **It asks for nothing.** `f` has no parameters, and no entry but `&Abort`, which is lent for the run only. It has no `gives` and no logical result. Its one result is owned, and the
   type of the result reaches no root permission.
2. **Nothing in it is unknown.** The arguments `a..`, logical ones among them, mention no variable of any kind, whatever its bounds.
3. **It rests on nothing that is made, and not on the declaration in which this `run` occurs.**

A declaration *rests on* each declaration that it names, in its signature, its body and the proofs in them, and on all that those rest on. It makes no difference whether what it names
runs, is erased or is logical. These points make it exact:

- What the end of a value's life calls counts as named.
- The location of a `static mut` (`static.mut.handle`) is a constant. To name only that is not to name the static.
- The member of a trait for a type that is known is the one of its implementation. For a type that isn't, it is that member in every implementation.
- To take the address of a function is not to rest on it, but only on what its signature names. In return, neither `f` nor anything that it rests on calls a function through a pointer, also
  one that is passed as a closure, or through a trait value.
- To name a function without a body is also to name every member of the implementations that its bounds ask for. `f` rests only on these functions without a body: the primitive operations
  (`core.check.prim`), functions that are erased, and those of the list below. So it rests on no C function, no `thread::start`, no `has_avx2` and no step on a cell that may be shared. Neither `f` nor anything that it rests on has an assembly block.
- Type arguments are not told apart: `g::<A>` and `g::<B>` are one declaration.

The list, which a later function of std can join if it runs nothing of the program and tells nothing of the machine or of an address:

- `size_of` and `align_of`;
- making the empty value of a container, as in `Vec::new`, and unwritten memory;
- making a cell from a value, and taking the value out of a cell that `f` owns whole;
- moving, reading and writing memory that `f` owns or has borrowed with `&mut`, and turning a pointer to it into one of another type;
- reading what a handle to a plain static leads to;
- making and ending a lifetime of `f` itself, and lending and reading through a reference in it.

So all runs of a program can be put in an order in which each rests only on earlier ones.

r[core.check.static.made]
For the content `run f = d` of a made static the core checks `f` as any function, `core.check.run`, and that the result of `f` has the type of the static (for a `ThreadLocal<T>`, `T`).
It checks itself that the type of the static is allowed: by `static.shared.class` for a shared static and a `static mut`, and by `static.thread` and `rt.own.loop` for a `ThreadLocal`. So the type of a shared static has to be `Send`, since a run makes the value in no
particular thread. It also checks that `d` has the
shape of that type:

- each number is in range, each variant exists, and each address is that of a static or function of the right type;
- `absent` stands exactly where there are no bytes, also for `()`, a struct without fields and an array without elements, and is an unknown value for a proof about the other parts, and `unwritten` only where the type allows it;
- where the compiler gives a proof for a proof field, or a proof component of a tuple, of these data, the proof is checked.

It doesn't check that `f` returns `d`, or that `f` returns at all. That is trusted (`trusted.evaluator`).

r[core.check.array.made]
The core has two more array values. The first is for a block that the compiler runs:

```
f<a..> : () -> T      run f<a..> = d  by core.check.run, and d has the shape of T
----------------------------------------------------------------------------------
[run f<a..> = d; n] : [T; n]     its content is a new list L with  len(L) = n
```

It needs no permission, since `f` has run already. At run time it stores `d` in each element, and calls nothing.

The second is for a block that calls no function and has a `Literal` type. Such a block is a constant without a name, `c`, with the parameters that it mentions (`core.syntax.const.item`, `core.check.const.item`):

```
c<a..> is a constant of type T      T is Literal
------------------------------------------------------------
[c<a..>; n] : [T; n]     its content is  replicate(n, c.model<a..>())
```

It means a use of the constant for each element, so nothing about it is new to the core.
