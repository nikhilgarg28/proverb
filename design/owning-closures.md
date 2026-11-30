# Closures that own their captures

- **Status:** accepted

A study of closures as storable values. The rules are in chapter 4 of the
specification (`fn.closure.move`).

## The need

A closure today captures places and does not escape: it may be passed to a
function and called, and nothing else. Three designs need one that can be
kept:

- a task's entry, kept by a scheduler ([async](async.md));
- the function inside an iterator adapter ([iteration](iteration.md));
- a callback stored in a data structure.

## Proposal

`move |params| body` is a closure that captures by value. It is an ordinary
value of a type with no name.

**Captures.** Each variable the body mentions is moved into the closure
where it is written, or copied if its type is `Copy`. A place held by `&`
or `&mut`, and an alias, cannot be captured: that would put a borrow in a
value. A `Ref<k, T>`, a handle, a `StaticStr` and a permission are values
and can be.

**Type.** The closure is an anonymous struct whose fields are its captures.

| Its captures | The closure is |
|---|---|
| All `Copy` | `Copy` |
| Any that is not `Discard` | `!Discard` |
| Otherwise | Move-only, dropped field by field |

This is the one place a type's class follows from its contents without
being declared, because there is no declaration to write it on.

**What it implements.** Where a type parameter bounded by an interface with
exactly one method is expected, the closure implements that interface, and
its body is the method's.

```
interface Entry<W> { type Out; fn run(self, w: &mut W) -> Out; }

io.spawn(move |io| { let _ = handle(io, conn); })
// an anonymous struct { conn: Conn } with: impl Entry<I> for it { fn run(self, io) { .. } }
```

**How often it may be called** is the method's receiver, as written in the
interface:

| Receiver | The body sees its captures | Calls |
|---|---|---|
| `self` | By value; may move them out | Once |
| `&mut self` | By `&mut`; may change them | Many |
| `&self` | By `&`; may read them | Many |

The standard library has one interface of each kind for plain calls. Any
one-method interface works, so the language knows none by name.

**Contracts.** The method's `needs` and `gives` in the interface apply to
the closure's body. So a stored closure can carry a contract, which a
closure type `|A| -> R` cannot.

**Associated types** of the interface, such as `Out` above, are taken from
the body.

## What stays the same

A closure written without `move` is unchanged: it captures places, cannot
be stored, and is what an `f".."` literal is. A `move` closure may be
passed where a closure type is expected, and is then called through `&` or
`&mut`.

## In the core

Nothing is added. A `move` closure elaborates to a struct declaration, a
struct value, and an implementation.

## What it does not give

- **A collection of different closures.** Each closure has its own type, so
  a `Vec` of callbacks with different bodies needs interface values, which
  the language does not have. A scheduler's queue of tasks is handled
  inside the trusted fiber layer for that reason.
- **A name for the type.** A function that returns a `move` closure cannot
  write its result type. It can take the closure as a generic parameter
  instead, or return a named struct that implements the interface.
- **Recursion.** A closure cannot call itself.

## Decisions

| Decision | Reason |
|---|---|
| `move` closures as anonymous structs that own their captures | Three designs need a closure that can be kept |
| The closure implements the one-method interface its bound names, and the receiver decides how it may be called | No interface is known to the language by name |
| Its class follows from its captures | There is no declaration to write it on |
| A mention of a field captures that field | It matches partial moves |
| No name for the type and no result type given only by an interface | A separate feature |

## Not done

- Whether a function may return a `move` closure at all without a way to
  write its type. A form such as `-> impl Entry<W>` is the usual answer
  and is a feature of its own.
- The exact rule for when a body that needs `self` by value is rejected
  under an interface whose receiver is `&mut self`.
