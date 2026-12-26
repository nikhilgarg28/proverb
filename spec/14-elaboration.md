# 14. Elaboration

Elaboration translates a surface program into the core calculus of chapter
13. It is where everything implicit in the surface language is decided. The
result is checked by the core's rules, so an error in elaboration can cause
a rejection and never an unsound acceptance.

## What elaboration decides

r[elab.decides]
Elaboration makes explicit:

1. every move, copy and drop;
2. every opening and closing of a struct place;
3. every proof (each hole becomes a term) and every permission argument;
4. every index equality on a permission;
5. which implementation a method or operator call means;
6. the join points and loop parameters that carry facts across merges.

## Table of translations

r[elab.target-width]
The selected target's width and layout facts are available before source
literal checking, constants or proofs use them. During elaboration,
`usize`/`isize` numeric representations become concrete widths before core
validation, consistently with their snapshots and contracts. Retain source
primitive and resolved declaration/instance identity for checks that need
it; sharing a width does not merge implementations or permit conversions.
Runtime IR and emitted code use concrete widths, including fixed-width
integer names in a future Rust exporter. Native-size API/ABI adaptations
are explicit and justified. Artifacts enforce their target assumptions;
retargeting requires revalidation. No runtime width dispatch is introduced.

r[elab.table]

| Surface | Core |
|---|---|
| A bare variable or place in value position | `copy p` if its type is `Copy`, otherwise `move p` |
| `let x = e;` | `var x: T; x := r;` |
| `let mut x = e;` | The same; mutability is a surface check |
| An integer literal | A constant carrying its resolved integer type and checked value |
| A struct literal containing permissions | An open destination, field initializations and `put`s, then `pack` |
| Explicit by-value struct destructuring | `destruct`, then each field's binding and cleanup |
| `p = e;` on an initialized place | `t := replace(&mut p, r)`, then the drop of `t` ([mach.assign](82-proposed-machine-model.md)); for an element of a built-in array or slice, [elab.element](#rules-that-need-more-than-a-table-row) |
| `p = e;` on a place with a field moved out | Each field still in `p` moved to a temporary, then `p := r`, then the drops of the temporaries |
| A place going out of scope | Its drop, then `end x` |
| A drop of a value of type `T` | Nothing if `T` is plain; a call of `T`'s `drop` and then the drops of its fields in order if `T` implements `Drop`; a call of the drop function passed for `T` if `T` is a type parameter not marked `?Discard`; otherwise the drops of its fields. An error if `T` is linear or is a parameter marked `?Discard` |
| A move of a field of a whole place, or an assignment to one that a sibling's type mentions | `unpack p` first |
| A use of an open place as a whole | `pack p using (..)` first, with a hole for each index equality |
| `x.m(args)` | `m<..>(M x, args)` for the implementation chosen by type, or `I::m<T, ..>(M x, args)` where the type `T` of `x` is a type parameter bounded by `I`; `M` is the mode of `self` |
| `a + b`, `a / b`, `a < b` | A primitive for built-in types, with a proof argument if the operation is proved; otherwise the trait method |
| `v[i]`, `v[a..b]` on a built-in array or slice | An element or range place, [elab.element](#rules-that-need-more-than-a-table-row) |
| `v[i]` on any other type, `*r` | A hold of the accessor `at`, `at_mut`, `deref` or `deref_mut` for the statement that uses the place, [elab.accessor-extent](#rules-that-need-more-than-a-table-row) |
| `let x = &p;`, `let x = &mut p;` | `hold x = M p`, released at the end of the block, [elab.hold](#rules-that-need-more-than-a-table-row) |
| `using<K> HEAD as PAT { body }`, `<K>` and `as PAT` each optional | `hold x = & p` and `enter PAT := enter(&x)`, then `exit(&x, held)` and `release x` at the end of `body`, with `&mut` for `&` throughout where the scope is a `ScopeMut` ([ops.using.exclusive](06-operations.md)); a head that mixes the two holds each component, then enters each; a tuple scope of known type may lower to its components' enters in order and exits in reverse, [elab.hold](#rules-that-need-more-than-a-table-row) |
| A call with a `needs` block | Each proof entry becomes a hole, resolved to a term; each permission entry is found by exact type among the permissions in scope |
| `f(x) # (h, t)` | The same call with those entries given |
| `let y # t = f(x);` | The call's logical results bound to the given names |
| An unnamed logical result | Bound to a fresh name; it is then a known fact or an available permission |
| A named result `-> (r: T)` | A local `r` returned at the end |
| `move \|x\| body` | A struct declaration with one field for each capture, a value of it, and an implementation of the trait its bound names |
| `match e { .. }` | `case` by the scrutinee's mode; nested patterns become nested cases |
| `match` on a union | `select p as V using t` for the one live arm; every other arm must elaborate to `unreachable` |
| `if c { a } else { b }` followed by more code | `case` with both arms jumping to a join point |
| `while c { body }` | `loop` whose body tests `c` and breaks. The loop's exit carries the negated condition when the body has no `break` of its own |
| A call of a logic fn with a permission in its signature | `step` |
| `for i in a..b { body }` | A counter local and a `loop`, with `a <= i && i < b` as a fact in the body |
| A kept binding `let mut h: A = t;` | A logical parameter of each loop and join point it crosses |
| An assignment `h = t;` to a kept binding | A new logical `let`; the value passed at the next `continue` or `jump` |
| `e?` (RFC 0002) | One call of Try::branch and a `case`; the continuing arm specializes the `gives` proof to `Continue(x)` and binds it if requested (ops.try.fact); the breaking arm reconstructs the destination carrier, cleans up crossed scopes and returns or jumps to the local try continuation |
| `try { body }` (RFC 0002) | A result place and join point; normal completion calls Try::from_output, cleans up the block and jumps with the result initialized |
| `assert(c)` | A call of the library function |
| A function's name where a function pointer type is expected | `fn g<..>`, its address |
| `f(args)` where `f` is a function pointer | `call f(args)` |
| A static in an expression | The place `static X` |
| `X.acquire()`, `X.release(p)` for a `static mut X` | Calls of `X::acquire` and `X::release` |
| A string or byte literal | A `&` of a range of an anonymous static that holds its bytes |
| A closure | A core closure; its captures are borrows of the enclosing places it uses, and its body is checked to leave each whole |
| A generic function with trait bounds | A function whose type parameters carry their bounds, [elab.dict](#rules-that-need-more-than-a-table-row) |
| A trait | A trait declaration in `D` |
| An implementation | An implementation declaration in `D`, naming a function or term for each member |
| An accessor | A core function whose result has a mode |
| `final!(x)` in a `gives` block | `final x` |
| `snap!(x)`, `model!(x)`, a place named in logical code | The content term of the place, or its model |

### Recursion with a measure

A logic fn with a measure, `#[decreases(m)]` ([logic.fn.total](05-logic.md)),
elaborates to three definitions. Its functional `f.body` is the fn's body with each
recursive call `f(ys)` written as a call of one more parameter `r`, the
recursion, at the call's arguments and a proof that `m(ys) < m(xs)`, found
like any other hole. `f.fuel` is recursion on a `Nat` fuel `k` with
`m(xs) < k`: at `k + 1` it is `f.body xs` with `f.fuel k` as `r`, and at `0`
the bound is absurd. `f` itself is `f.fuel (m(xs) + 1)`. So a call at closed
arguments computes by kernel reduction, and the trusted kernel is unchanged.
A call at open arguments is not unfolded by conversion: `unfold!(f(xs))` is
`f.body xs (fun ys _ => f(ys))`, and the equation `f(xs) === unfold!(f(xs))`
is the theorem `f.unfold`. Elaboration proves it for each such fn whose
result is not a proof, from two lemmas: any two fuels above the measure
give the same value (by induction on the fuel), and the functional gives
equal values for two recursions that agree at every call (by congruence
through the body). A body that makes a recursive call where congruence does
not pass leaves `f` without its equation, and `unfold!` of it then has no
proof: in a type, inside a function value, or under structural recursion.
A measure is a `Nat`; an `Int` measure and a generic fn with a measure are
not supported yet.

## Rules that need more than a table row

r[elab.hole]
A hole is resolved where it stands by the three steps of
[logic.hole](05-logic.md). The term found is written into the core program.
If no step succeeds, elaboration fails with the goal and the known facts.

r[elab.perm-search]
A permission entry not given explicitly is resolved by comparing its
required type, with parameters replaced by arguments, against the type of
each permission variable in scope. Types are compared syntactically after
evaluation. Exactly one must match.

r[elab.index-eq]
Where a named permission of type `K(t1, ..)` is used at type `K(u1, ..)`,
elaboration inserts `cast` with a hole for each `ti === ui`.

r[elab.kept]
A kept binding declared outside a loop and assigned inside it becomes a
logical parameter of the loop, with its declared type as the parameter
type, read at the contents the loop's listed places have at the top. The
binding's value on entry is the argument on entry. At each `continue`, the
binding's current value is the argument. A binding not reassigned on some
path since a place it reads was written has a value of the wrong type
there, and the `continue` does not check: this is the error "kept fact not
re-established".

r[elab.join]
At a merge after an `if` or `match`, each place that a path to the merge
writes is listed in the join point, and each kept binding assigned in some
branch is a logical parameter. A write on a path that leaves before the
merge, by `return`, `?`, `break` or `continue` or in a call that does not
return, does not count. A fact known in only one branch is not available
after the merge unless it is passed. A loop lists in the same way each place
that a path back writes, and the end of the loop each place that a path back
or a way to one of its exits writes (`elab.loop.writes`).

A write to a field lists that field and not the local it is part of: `x.f`
for a write to `x.f`, to an element of `x.f` or to the payload of its
variant. A field below another listed one is not listed itself. The local
`x` is listed where a branch writes all of it, where it is not whole at the
statement, and where the type of a sibling mentions a field on the way to
the one written. So a field that no branch writes keeps its value and what
is known of it.

A plain local that is available on only some paths is merged as
unavailable under `values.open.join`; it is not given a whole content
parameter. Later source uses are diagnosed before core checking.

r[elab.join.value]
For a place written in the branches of an `if c`, the join point also
receives the fact that the place's content equals `if c { t1 } else { t2 }`
of its contents at the two jumps.

r[elab.loop.writes]
The *top* of a loop is the point where each pass starts: before the
condition of a `while`, before a `for` takes its next item, and before the
body of a `loop`. A *path back* starts at the top, stays in the loop, and
ends at the top again, from the end of the body or from a `continue` of this
loop. Paths follow the written control flow, as in `ops.reachable`: no
condition is evaluated, so a write under `if false` is on one.

A *fact from before the loop* is one that is known when the loop is first
entered, for a `for` after its head is evaluated. At the top it is known if
no path back writes a place that it reads. A write that no path back passes
does not count there, as one followed by a `return`, by a `?` that leaves the
loop, or by a `break` of this loop. It does not count either when a loop
around this one comes to it again, since the loop is then entered anew.

After the top a pass knows what any code there would: what a condition, or
taking the next item, writes is forgotten in the body, in the first pass too.
At the condition-false exit, and at the start of the `else` block, a fact
from before the loop is known if neither a path back nor the way from the top
to there writes a place that it reads. The code after the loop knows it if no
path back writes such a place, and neither does a way from the top to the end
of the loop: to a `break`, or through the false condition and the whole
`else` block.

A path writes a place that it assigns or moves out, that it lends by `&mut`,
to a call, a closure or an alias, whether or not anything is written through
the loan, and that the end of a scope on it writes, by a `drop` or the exit of
a `using`. The scopes that a `continue`, `break` or `return` leaves are on its
path. Where only a part of a place is written, `elab.join` and
`logic.version` say what counts. The rule is about places alone: a kept
binding that the loop assigns, on whichever path, is still proved on entry
(`logic.kept.loop`).

```
while i < 10 {
    let mut j = 0;
    while j < 5 {
        if v[i] == j { i = i + 1; return i; }   // i < 10 is known in v[i]
        j = j + 1;
    }
    i = i + 1;
}
```

r[elab.dict]
Dictionary passing and specialization are two compilations of the same
checked core program, chosen after it is checked. The core program has no
dictionaries: a bound is part of a type parameter, and a call through it is
`I::m<T>` ([core.check.trait](13-core.md)). Passing dictionaries turns
each bound into a parameter and each such call into a call through it;
specializing replaces each type parameter by a type and each such call by
the implementation's function. Neither changes the checked program.

r[elab.accessor-extent]
An accessor call is a hold ([core.check.accessor](13-core.md)) that begins
just before the smallest statement that uses the yielded place and is
released just after it, or, where the place is bound by an alias, that is
released at the end of the alias's block and before each earlier exit from
it. The `final` facts of a `&mut` accessor are bound at the release,
except at an exit that returns the place as the enclosing accessor's
result ([core.check.accessor.pass](13-core.md)). Each index in an aliased
place is copied into an immutable temporary at the binding. Tuple aliases
project the one accessor parent hold; release follows the complete group
restoration in [fn.accessor.restore](04-functions.md), including nested
holds and retained remainder, on each exit. Rejoining views restores access
to the original storage and does not concatenate or copy buffers.

r[elab.hold]
An alias is a hold from the statement that binds it to the end of the
enclosing block, and a `using` from its head to the end of its body. Each is released at the end of the block and
before every `return`, `break`, `continue` and `?` that leaves it, after
the locals declared since have been dropped and ended. For `using`, the
call of the scope's `exit` with what it holds comes just before the release.
Holds are released in the reverse of the order in which they began, and
interleave with the drops of [elab.drop-order](#rules-that-need-more-than-a-table-row)
in the order of [ops.using.order](06-operations.md). What the
`exit` is passed is taken, before those locals are dropped, from the place
[ops.using.deed](06-operations.md) says. That place is a core local of its
own, declared outside the block's body, so that joins and loops treat it as
any other. Where there is no permission to take the program is rejected; its
core program could not exit the scope
([core.check.enter.pinned](13-core.md)).

r[elab.element]
On a built-in array or slice, `v[i]` is the element place `v[i; t]` and
`v[a..b]` the range place `v[a..b; t]`, each with a hole for its bound.
Where two element or range places of one array or slice are arguments of
one call, or held at once, each `apart` proof is a hole. Assigning
`v[i] = e` is `replace(&mut v[i; t], e)` and the drop of the value it
returns.

r[elab.drop-order]
At the end of a block, locals are dropped newest first. Inside a `Drop`
implementation's `drop`, the fields of `self` still initialized at the end
are dropped in declaration order.

## A worked example

Surface, for a vector bound to one allocator (the allocator argument and
the failure path of `examples/vec.prvb` are left out to keep the
translation short):

```
fn push(&mut self, x: T)
    gives(@(final!(self) === self.push(x)))
{
    if self.len == self.cap { self.grow(); }
    let n = self.len;
    let (cell, rest) = split_first(self.spare);
    let () # filled = init(self.buf.offset(n), x) # (cell);
    let grown = append(self.init, filled);
    self.len = n + 1;
    self.init = grown;
    self.spare = rest;
}
```

Core, with `s0` the content of `self` at entry:

```
fn push<T>(self: &mut Vec<T>, x: val T; ) -> (val (); g: @(model(final self) === model(s0).push(model(x))))
{
    var c: bool;
    c := eq_usize(copy self.len, copy self.cap);
    join J[self -> s](room: @(s.len < s.cap), same: @(model(s) === model(s0))) =
        unpack self;
        // self -> { buf -> b, len -> n0, cap -> c0,
        //           block -> k1 : Block(a, b.addr, c0 * size_of<T>()),
        //           init  -> k2 : Range<T>(b.addr, 0, n0, 1),
        //           spare -> k3 : UninitRange<T>(b.addr, n0, c0) }
        var n: usize;
        n := copy self.len;
        take k3 := self.spare;                             // self.spare is now moved-out
        step cell, rest := split_first(k3, room);
        var q: Ptr<T>;
        q := offset<T>(copy self.buf, copy n; in_block(&self.block, room));
        () := init<T>(copy q, move x; cell) -> (filled, hf);
        take k2 := self.init;
        step grown := append(k2, filled);
        self.len := add_usize(copy n, 1);                  // may abort
        step grown2 := cast(grown, e1);                    // e1 : n0 + 1 === the new len
        put self.init := grown2;
        step rest2 := cast(rest, e2);
        put self.spare := rest2;
        pack self using (e3, e4);                          // self -> s2
        end q; end n; end c;
        return ((); t)                                     // t : model(s2) === model(s0).push(model(x))
    in
    case copy c of {
        true  => () := grow<T>(&mut self; ) -> (g1, g2);    // self -> s1; g1 : model(s1) === model(s0)
                 jump J(g2, g1)
      | false => step b := range_bounds(&self.spare);   // len <= cap, from the share's validity
                 jump J(lt_of_le_ne(b, h_ne), eq::refl(model(s0)))
    }
}
```

What the translation shows:

- The `if` with no `else` becomes a `case` whose arms jump to `J`. `J` lists
  `self` because one arm wrote it, and takes as parameters the two facts
  the rest of the body needs. Neither arm's other facts survive.
- The partial moves of `self.spare` and `self.init` are preceded by one
  `unpack`. The three assignments are initializations of moved-out or
  rewritten fields, and one `pack` closes the place, carrying the index
  equalities for the dependent fields.
- `e1` to `e4`, `t`, and the arguments to `J` are the terms the surface
  program's holes resolved to.
- `add_usize` has no proof argument and may abort. `offset` is proved and
  takes one.
- Every local ends with `end`, and `x` was moved into `init`.

## Properties of elaboration

r[elab.untrusted]
Elaboration is not trusted. Its output is checked by the rules of chapter
13, and a core program that does not check is rejected whatever the
surface program looked like.

r[elab.deterministic]
Elaboration is deterministic: the same surface program and the same
imported signatures give the same core program. Resolved holes may be
stored, and a stored term is used in place of a search.

r[elab.local]
Elaborating a function uses only the signatures of the functions it calls,
never their bodies.
