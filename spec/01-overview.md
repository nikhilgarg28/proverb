# 1. Overview

## Goals

r[overview.goals]
Proverb is a systems language whose whole definition can be formalized: the
language, its memory model, and its interface to C. It has no garbage
collector, no `async`, and no `unsafe` escape. Its reference implementation
compiles to C.

r[overview.non-goals]
The first version has no interior mutability, no dynamic dispatch, no
escaping closures, no threads, and no macros. Chapter 12 lists these and
says what each is waiting for.

## Two design rules

r[overview.rule.traits]
The language may be aware of traits and never of library types. Where
syntax needs library support (indexing, dereference, `?`, `for`), the syntax
is defined in terms of a trait, and any type may implement it.

r[overview.rule.signatures]
Everything a function needs from its caller, and everything it gives back,
appears in its signature. There are no ambient capabilities and no effects
tracked outside signatures.

## Three sorts of thing

r[overview.sorts]
A program manipulates three sorts of value.

| Sort | What it is | May be duplicated | Exists at run time |
|---|---|---|---|
| Data | Integers, structs, pointers, and so on | If its type is `Copy` | Yes |
| Proofs | Evidence that a proposition holds | Always | No |
| Permissions | The right to do something with a charter | Never | No |

Proofs and permissions are *logical*: they are checked and then erased.
A runtime struct may hold logical fields; they occupy no space.

## What can go wrong at run time

r[overview.aborts]
A Proverb program can stop abnormally in exactly four ways: an arithmetic
overflow, an allocation failure in a function that chose to abort on it, a
failed `assert`, and an explicit `abort`. All four terminate the process.
There is no unwinding and no recoverable panic.

r[overview.no-ub]
A program accepted by the checker has no undefined behaviour, provided every
trusted C declaration it imports states a true contract and every admitted
source assumption is true of its captured values whenever execution reaches
that site (chapter 11).

r[overview.partial]
Proofs are of partial correctness. A function's `gives` block holds when the
function returns. A function that loops forever or aborts gives nothing and
is accepted.

## Notation used in this specification

```
fn name<T>(x: T, y: &U, z: &mut V) -> (r: R)   // results may be named
    needs(..)                        // proofs and permissions taken
    gives(..)                        // proofs and permissions returned
{ .. }

@(P)                                 // the type of proofs of proposition P
a === b                              // logical equality
_                                    // a hole: the checker finds the proof
f(x) # (h, share)                      // pass proofs or permissions explicitly
let y # share = f(x)                   // bind returned ones explicitly
final!(x)                            // the value a `&mut` parameter has on return
snap!(x)  model!(x)                  // capture a place's snapshot or model
```

The three modes are: unmarked (by value), `&` (read-only borrow), `&mut`
(exclusive borrow). They are written in declarations and at call sites.
They are passing conventions, not reference types: a borrow cannot be
stored. A place may be given a name for the rest of a block.
