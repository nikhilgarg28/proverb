# What the core knows

- **Status:** accepted

The core calculus of chapter 13 is what soundness is stated for. The Lean
model checks it and the compiler's core checker implements it. This record
settles which forms the core has and which parts of the language it leaves
to the library and to elaboration. Its rules are in chapters 3, 6, 10, 13,
14 and 16; the decisions below were accepted as recommended.

## The problems

1. **The model's core knows lifetimes.** To check `using` it has a `lend`
   statement that makes a lifetime, a reference type, reads and writes
   through references, and a content state for "lent for a lifetime".
   Chapter 10 says the language knows nothing about the lifetime library,
   and chapter 13 has no rule for `using` at all.
2. **The model's core has `assert`,** which chapter 6 defines as a library
   function.
3. **The core has no function pointer.** Chapter 4 has `fn(..) -> R` and
   `extern fn(..) -> R`; the core has no such type, no address of a
   function and no call through one. Chapter 14 turns a trait into a
   struct of function values with contracts, which no core type can hold.
4. **The core has no slice, no `str`, no element place with its bound, and
   no static.** Chapter 3 lets two `&mut` elements of one slice be passed
   together when their indices are proved different; the core's rule is
   that arguments do not overlap unless both are `&`.

## Lending a place needs a hold

`lend` is an accessor: `fn lend(&self) -> &Lending<Self>`. The core checks
a call of it from its signature, as it checks any call, and needs to know
nothing about it. The same holds for `enter` and `exit` of the lending
scope and for every rule of the lifetime library.

What a signature cannot say is that a place stays held until a permission
is consumed. A `&` argument stops being borrowed when the call returns,
and the `Ref` that `enter` returns must stay valid after it has. If the
core checked only signatures and held the place for a block, this would be
accepted:

```
struct Esc { k: Lifetime, r: Ref<k, u32>, a: Alive(k) }    // dependent fields
fn hide(e: Esc) -> Esc { e }

hold x = lend<u32>(&n);
enter r := enter<u32>(&x) -> (k, a);
out := hide<>(Esc { r = move r; k = k, a = a });           // Esc mentions no k
release x;
// n can now be written or ended while out.r reads it, with out.a in hand
```

Scoping the key does not help: the result of `hide` is a fresh value, and
no term mentions `k` any more. What makes lending sound is that the
particular deed `enter` gave reaches `exit` before the hold ends.

For memory reached through a permission, lending needs nothing of the
core: the lifetime rules are stated over any permission, and the
permission is the ownership. A hold is needed only to lend a local or a
part of one, because the core's ownership of a place is not a permission.

Languages with first-class references track the extent of each borrow in
the type checker. Here the extent is written: a hold begins and ends at
statements, and the core checks the rest.

### Options

- **A.** The core has a hold (`hold x = M p` and `release x`) and an
  `enter` statement for a scope's `enter`. The deed `enter` gives is
  pinned to the hold: it may be borrowed, it is passed by value only to
  the scope's `exit` on the same place, and it must be gone before
  `release`. Elaboration writes the call of `exit` before each exit from
  the block. Run-time behaviour is unchanged: `exit` is an ordinary call.
- **B.** As A, but the core runs `exit` itself at each exit from the
  block, as a finalizer. Elaboration is simpler, and the core's run-time
  semantics gains an action on control-flow edges.
- **C.** Keep a lending statement in the core, with a content state for a
  place lent for a lifetime. The core then knows lifetimes, and the
  lifetime rules become checker rules.

A is chosen. The core knows the trait `Scope` by name and nothing about
what implements it, as chapter 6 says of the language.

A hold is two statements, `hold` and `release`, not a block. They fit the
core's explicit control flow: no core statement falls through, every path
ends in a return, a jump or an abort, and a hold is part of the state the
checker follows along each path, as an open struct is. What a block would
give by its shape, the checker enforces:

- at a return no hold is in force, except the one an accessor passes to
  its caller, and every scope's deed has reached its `exit`
  (`core.check.hold.exit`, `core.check.release`);
- the holds in force agree where paths meet and round a loop
  (`core.check.hold.exit`);
- a hold is not released while another hold made from it is in force
  (`core.check.release`).

A block would still need rules for early exits and for passing an
accessor's hold to its caller. Neither form costs anything at run time.

Holds in the core may end in orders that nested blocks would not allow.
The two forms are equivalent for what elaboration produces, not for every
core program: elaboration releases holds in the reverse of the order they
began, interleaved with drops as `ops.using.order` says (`elab.hold`).

The hold is the same construct an alias (`let x = &mut p;`) and an
accessor call need: the place stays held from the binding until the
release, and a `&mut` accessor's `final` facts are bound at the release.
So one form serves aliases, accessor calls and scopes, and the core checks
what elaboration used to be trusted to check: that nothing overlapping a
held place is used while it is held.

The deed rule is deliberately conservative. A helper may borrow the deed;
nothing but `exit` may take it by value, not even a helper that gives it
back. "The deed is back before the scope ends" would admit more programs,
but the checker would then have to follow the deed through calls, fields
and other values. That can be relaxed later without changing what any
accepted program means.

### What moves to the library

`Lifetime`, `Alive`, `Dead`, `Ref`, `RefMut`, `Lent`, `Lending` and
`LendingMut` are types of `std::lifetime`. The eleven rules are trusted
declarations of that module: functions with contracts and no checked body,
except that Project and Split have checked bodies and are trusted only to
build the reference (RFC 0105).
The core has no rule that mentions them. The trust does not shrink; it
moves from checker rules to declared contracts, which is where the memory
primitives' trust already is, and the soundness argument shows each
contract holds given the core's rule for holds.

A lifetime is new on every entry because the rule *New* says so, for each
run of the call, including each pass round a loop. The core's fresh names
for a call's logical results are only names: two of them may stand for
equal values. Distinctness is part of what `trusted.lifetimes` assumes.

How `std` writes a trusted declaration is not settled
([std-trusted-declarations](../issues/std-trusted-declarations.md)). Until
it is, a trusted declaration is a function of `std` the trust model
lists, with no body.

## `assert`

`assert` is an ordinary function of `std` whose body branches on its
argument and calls `abort` in the false arm. The true arm knows `c === true`
from the branch, which is the fact its `gives` block promises. It needs no
trust and no form of its own in the core.

## Function pointers

The core gets the types `fn(M T, ..) -> T` and `extern fn(T, ..) -> T`, an
operand that is the address of a function, and a call through a pointer.
The operand exists for a function with no `needs` and no `gives`, with
every parameter given ([fn.pointer.from](../spec/04-functions.md)). A call
through a pointer is checked by the types and modes of its parameters and
nothing more ([fn.pointer.call](../spec/04-functions.md)). A value of an
`extern fn` type is not called in the core
([trust.abi.call](../spec/11-trust-and-c.md)).

## Traits

A function pointer carries no contract, so it cannot hold a trait's
members.

- **I1.** Traits stay abstract in the core. `D` holds each trait
  and each implementation. A type parameter carries its bounds, a call
  through a bound is checked against the trait's declaration of the
  member, and a law is a term of the logic whose type comes from that
  declaration. Passing dictionaries and specializing are two compilations
  of the checked core program ([gen.compile](../spec/07-generics.md)),
  chosen after checking.
- **I2.** The core gets function types with contracts, for its own use, so
  that a dictionary is a core value. The checker then reasons about
  contracts of values, which is higher-order.

I1 is chosen. The core stays first-order and every call is checked from a
declaration.

## Slices and elements

`[T]` and `str` are types of the core. A place of such a type is never a
local and is never moved, copied or assigned: it is a parameter held by `&`
or `&mut`, a place an accessor yields, or a part of an array or a slice.
Its length is the same in every version of it ([types.slice](../spec/02-types.md)).

An element place `p[o; t]` and a range place `p[o1..o2; t]` carry the proof
that they are in bounds. An element is never moved out: tracking a
moved-out element at an index only known symbolically would need open
states for arrays. An element is copied, borrowed, or exchanged by a call
that takes it by `&mut`, such as `replace`, which needs no trust:

```
fn replace<T: ?Discard>(p: &mut T, x: T) -> (old: T)
    gives(@(snap(old) === p), @(final(p) === snap(x)))
{ let old = p; p = x; old }        // p is whole again before it returns
```

Assigning to an element is `replace` and a drop of the old value.

One rule gives the content of the whole after a part is passed by `&mut`:
the part's new content is put into the whole's (`t{f := v}`,
`t.update(i, v)`, `t.splice(lo, hi, v)`). It is the rule for a field of a
whole struct as much as for an element. Changing `p.x` of a `Point` does
not open the `Point`. A struct whose sibling field's type mentions the
field a path goes through, at any level of the path, is still opened
first: changing `r.buf.len` opens `r` when `r.inv` speaks of `r.buf`, so
the stale proof is caught where the struct closes. Facts stated before the
change keep speaking of the old content, which is the version they were
proved of.

Before this rule, the model opened the struct for every `&mut` of a field.
The rule keeps that only where a sibling depends on the field.

Two arguments of one call that are parts of one place overlap unless they
are different fields, or the call carries a proof that their indices or
ranges are apart. This is [values.exclusive.elements](../spec/03-values-and-places.md)
written out.

## Statics

A `static` is a place root: read with no permission, never written, moved,
borrowed by `&mut` or ended. Its content is the term of its initializer. A
`static mut` is storage at an address, `X.addr`; it is reached only through
the permission its trusted `acquire` gives ([static.mut](../spec/03-values-and-places.md)).
At the start of a run every static's block holds its initial value, and the
permission of each `static mut` is with the static.

## Decisions

| # | Decision | Chosen |
|---|---|---|
| C1 | The core knows no lifetime, reference or lending. The lifetime rules are trusted declarations of `std::lifetime` | Yes |
| C2 | A hold (`hold`, `release`) and `enter` with a pinned deed, checked statically; `exit` is an ordinary call written by elaboration (option A) | A |
| C3 | Aliases and accessor calls are holds, and the core checks that a held place is not used through anything else | Yes |
| C4 | `assert` is a checked `std` function; the core has no form for it | Yes |
| C5 | Function pointer types, the address of a function and a call through a pointer are in the core | Yes |
| C6 | Traits are abstract in the core; dictionaries and specialization come after checking (I1) | I1 |
| C7 | `[T]` and `str` in the core; element and range places carry their bound; elements are never moved out | Yes |
| C8 | `&mut` of a part of a whole place updates the whole's content, except where a sibling's type depends on the field at some level of the path; overlapping parts need a proof that they are apart | Yes |
| C9 | Statics and `static mut` in the core | Yes |

## Rules

New rules:

| Rule | Meaning |
|---|---|
| `core.syntax.decls` | `D` holds types, functions, logic declarations, traits, implementations and statics |
| `core.ctx.unsized` | Where a place of type `[T]` or `str` may be |
| `core.check.call.part` | `&mut` of a part updates the whole |
| `core.check.apart` | When parts of one place overlap, and the proof that they do not |
| `core.check.element` | Element and range places: bounds, no move, no assignment |
| `core.check.len` | The length of a slice place |
| `core.check.hold` | What a hold of a path does |
| `core.check.release` | Ending a hold, and the `final` facts of a `&mut` accessor |
| `core.check.hold.exit` | No hold at a return; holds agree at join points |
| `core.check.enter` | `enter` only on a place held by `&`, once per hold |
| `core.check.enter.pinned` | The pinned permission: borrowed, passed by value only to `exit`, gone before `release` |
| `core.check.fn-address` | The address of a function, and its type |
| `core.check.call-pointer` | A call through a pointer |
| `core.check.trait` | A call through a bound, and an implementation's members |
| `core.check.static` | Reading a static |
| `core.check.static-mut` | A `static mut`'s address and its permission |
| `core.dyn.static` | Statics at the start of a run |
| `elab.hold` | How aliases and `using` become holds |
| `elab.element` | Indexing a built-in array or slice, and assigning to an element |
| `values.element.move` | An element of a built-in array or slice is not moved out |
| `mod.std.trusted` | A function of `std` may be trusted, as the trust model lists |

Restated:

| Rule | What changed |
|---|---|
| `core.shape` | Borrows are holds |
| `core.syntax.types` | `char`, `int(size, s)`, `[T]`, `str`, function pointer types, associated types, declared logical types |
| `core.syntax.places` | Places are paths: no accessor call; elements and ranges carry their bound; statics; function addresses |
| `core.syntax.statements` | `hold`, `release`, `enter`; `apart` on calls; calls of trait members and through pointers; tuple and array values |
| `core.syntax.functions` | Bounds on type parameters; a function with no body is a trusted declaration |
| `core.syntax.none` | No trait values; no lifetime, reference, lending or `assert` |
| `core.ctx`, `core.ctx.content`, `core.ctx.own`, `core.ctx.drop` | Holds recorded in `G`; a `static mut` as a home; a parameter's drop resolved at compilation |
| `core.check.call` | Trait members, holds, `apart`, the parts of a whole place, `Scope`'s functions |
| `core.check.accessor` | An accessor call is the head of a hold |
| `core.check.alias` | An alias is a hold |
| `core.check.accessor.pass` | Returning a held place passes the hold on |
| `core.check.accessor-def`, `core.check.return`, `core.check.end` | Statics as roots; no hold at a return or on an ended local |
| `core.dyn.state`, `core.dyn.erasure`, `core.dyn.steps` | Statics, holds, elements, ranges, pointers |
| `core.ghost.homes`, `core.sound.statement`, `core.sound.trusted`, `core.sound.kernel` | Trusted declarations in general; the lifetime library's obligation stated against holds |
| `elab.table`, `elab.dict`, `elab.accessor-extent` | Holds, elements, pointers, statics, literals; traits as declarations |
| `life.rules`, `life.lend` | The rules are trusted declarations; the core checks the condition of *Lend held* |
| `ops.assert` | Its body is checked |
| `trust.no-assume` | Outside `std` |

## Trust

`trusted.lifetimes` now names the declarations of `std::lifetime` and is
discharged against `core.check.enter.pinned`. `assert` was never trusted and
is not now. No other trust changes.
