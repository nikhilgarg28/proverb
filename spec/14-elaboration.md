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

r[elab.table]

| Surface | Core |
|---|---|
| A bare variable or place in value position | `copy p` if its type is `Copy`, otherwise `move p` |
| `let x = e;` | `var x: T; x := r;` |
| `let mut x = e;` | The same; mutability is a surface check |
| `p = e;` on an initialized place | The drop of `p`'s old value, then `p := r` |
| A place going out of scope | Its drop, then `end x` |
| A drop of a value of type `T` | Nothing if `T` is plain; a call of `T`'s `drop` and then the drops of its fields in order if `T` implements `Drop`; a call of the drop function passed for `T` if `T` is a type parameter not marked `?Discard`; otherwise the drops of its fields. An error if `T` is linear or is a parameter marked `?Discard` |
| A move of, or assignment to, a field of a whole place | `unpack p` first |
| A use of an open place as a whole | `pack p using (..)` first, with a hole for each index equality |
| `x.m(args)` | `m<..>(M x, args)` for the implementation chosen by type; `M` is the mode of `self` |
| `a + b`, `a / b`, `a < b` | A primitive for built-in types, with a proof argument if the operation is proved; otherwise the interface method |
| `v[i]`, `*r` | A call of the accessor `at`, `at_mut`, `deref` or `deref_mut`, in place position |
| A call with a `needs` block | Each proof entry becomes a hole, resolved to a term; each permission entry is found by exact type among the permissions in scope |
| `f(x) # (h, t)` | The same call with those entries given |
| `let y # t = f(x);` | The call's logical results bound to the given names |
| An unnamed logical result | Bound to a fresh name; it is then a known fact or an available permission |
| A named result `-> (r: T)` | A local `r` returned at the end |
| `move \|x\| body` | A struct declaration with one field for each capture, a value of it, and an implementation of the interface its bound names |
| `match e { .. }` | `case` by the scrutinee's mode; nested patterns become nested cases |
| `match` on a union | `select p as V using t` for the one live arm; every other arm must elaborate to `unreachable` |
| `if c { a } else { b }` followed by more code | `case` with both arms jumping to a join point |
| `while c { body }` | `loop` whose body tests `c` and breaks. The loop's exit carries the negated condition when the body has no `break` of its own |
| A call of a logic fn with a permission in its signature | `step` |
| `for i in a..b { body }` | A counter local and a `loop`, with `a <= i && i < b` as a fact in the body |
| A kept binding `let mut h: A = t;` | A logical parameter of each loop and join point it crosses |
| An assignment `h = t;` to a kept binding | A new logical `let`; the value passed at the next `continue` or `jump` |
| `e?` | `case` on the value; the failure arm returns |
| `assert(c)` | A call of the library function |
| A closure | A core closure; its captures are borrows of the enclosing places it uses, and its body is checked to leave each whole |
| A generic function with interface bounds | A function with a dictionary parameter per bound |
| An interface | A struct type of function values, logic functions and law proofs |
| An implementation | A value of that struct type |
| An accessor | A core function whose result has a mode |
| `final(x)` in a `gives` block | `final x` |
| `snap(x)`, `model(x)`, a place named in logical code | The content term of the place, or its model |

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
At a merge after an `if` or `match`, each place written in some branch is
listed in the join point, and each kept binding assigned in some branch is
a logical parameter. A fact known in only one branch is not available
after the merge unless it is passed.

r[elab.join.value]
For a place written in the branches of an `if c`, the join point also
receives the fact that the place's content equals `if c { t1 } else { t2 }`
of its contents at the two jumps.

r[elab.dict]
Dictionary passing and specialization are two compilations of the same
core program. Specialization replaces a dictionary parameter by a known
dictionary and inlines its members. It does not change the checked program.

r[elab.accessor-extent]
An accessor call's borrow extends to the end of the smallest statement
that uses the yielded place, or, where the place is bound by an alias, to
the end of the alias's block. Elaboration places the `final` facts of a
`&mut` accessor there and before each earlier exit from the block, except
an exit that returns the place as the enclosing accessor's result
([core.check.accessor.pass](13-core.md)). Each index in an aliased place is
copied into an immutable temporary at the binding.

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
    gives(@(final(self) === self.push(x)))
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
      | false => step b := range_bounds(&self.spare);   // len <= cap, from the token's validity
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
never their bodies, except for the bodies of `transparent` logic functions.
