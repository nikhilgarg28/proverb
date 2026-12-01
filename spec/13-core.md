# 13. The core calculus

The surface language of chapters 2 to 11 is defined by elaboration
(chapter 14) into the core calculus of this chapter. The core has no
implicit behaviour: every move, copy, drop, proof, permission, opening and
closing of a place is written out. Soundness is stated for the core.

## Design of the core

r[core.shape]
The core is a first-order, block-structured language over a store of
places, in which every logical value is an explicit term.

- **Runtime data lives in places.** A local is a place; fields and elements
  are sub-places. Mutation is assignment to a place.
- **Logical values are immutable.** Proofs, permissions and snapshots are
  bound once and never assigned.
- **Terms and resource steps are separate.** A pure logical value is a term
  of the logic, checked by the kernel. A permission is never produced by a
  term: it changes hands only in a resource step, which the core checks as
  a transition of the ownership context.
- **The checker runs a symbolic store.** For each place it tracks a logical
  term describing the place's current content. A write replaces the term.
  This is what "version" means in the surface language.
- **Control flow that merges goes through join points.** A join point and a
  loop head declare logical parameters. A fact that survives a merge or an
  iteration is one of those parameters.

## Syntax

r[core.syntax.types]

```
T ::= int(w, sign) | bool | float(w)          primitive
    | Ptr T                                   non-null pointer
    | [T; n]                                  array; n a literal or const parameter
    | (T, ..)                                 tuple
    | S<T..; t..>                             struct, enum or union applied to types and logical indices
    | !                                       empty
    | a                                       type parameter
    | A                                       a logical type (in a field or parameter position)

A ::= Int | Prop | @P | Snap T | K<T..>(t..)  | ..     the logic's types; K ranges over permission types

M ::= val | & | &mut                          modes
```

r[core.syntax.terms]
Logical terms `t`, propositions `P` and proof terms are those of the logic
(chapter 5). The core does not define them; it uses one judgement from the
kernel, `L |- t : A`, where `L` is a logical context. A term never has a
permission type and never mentions a permission variable, except to read
its snapshot.

r[core.syntax.steps]
A resource step `g` is one of: the token rules; the construction or
taking apart of a logical struct or enum that contains a permission; `cast`
on a permission; or a logic fn whose signature mentions a permission. A
step is checked by the rule `core.check.step`, not by the kernel.

r[core.syntax.places]

```
p ::= x                                       a local
    | p.f                                     a field
    | p[o]                                    an element of an array; o an operand
    | p@V                                     the payload of variant V (valid where the variant is known)
    | g<T..; t..>(arg..; t..)                 the place yielded by an accessor call

o ::= copy p | move p | c                     operands; c a constant

arg ::= o | &p | &mut p                     arguments

a ::= t                                       logical arguments: a term,
    | k | &k | &mut k                         a permission variable, by value or borrowed,
    | &p | &mut p                             or a permission held in a place, borrowed
```

r[core.syntax.statements]

```
s ::= var x: T; s                             declare a place, uninitialized
    | p := r; s                               initialize a moved-out place
    | let x.. := t; s                         bind pure logical values: a term of the logic
    | step x.. := g<T..; t..>(a..); s         a resource step: takes and gives permissions, may bind fresh names
    | take k := p; s                          move the permission held in the place p into the logical context
    | put p := k; s                           move the permission k into the moved-out place p
    | unpack p; s                             open a struct place
    | pack p using (t..); s                   close it; t.. prove the dependent fields' index equalities
    | case o of { V(x..) => s | .. }          branch on an enum tag or a bool, by value
    | case M p of { V => s | .. }             branch on the tag of a place; payload is p@V in each arm
    | select p as V using t; s                fix the variant of a union place; t proves it
    | join J[x -> v, ..](y: A, ..) = s in s   a join point
    | jump J(t..)
    | loop L[x -> v, ..](y: A := t, ..)
          exit [x -> w, ..](z: A, ..) { s }; s  a loop with logical parameters and an exit signature
    | continue L(t..) | break L(t..)
    | return (o..; t..)
    | abort
    | end x; s                                the local x leaves scope; it must be moved-out or plain

r ::= o                                       a moved or copied value, or a constant
    | op(o..; t..)                            a primitive operation; t.. are its proof arguments
    | f<T..; t..>(arg..; t..) -> (x..)        a call; logical results are bound to x..
    | S { f = o, .. ; f = t, .. }             a struct value; runtime and logical fields
    | S::V(o..; t..)                          an enum or union value
    | |x: M T, ..; y: A, ..| s                a closure
```

A call statement binds its logical results; its runtime result is the value
assigned. A function with no runtime result is called as `() := f(..) -> (x..)`.

r[core.syntax.functions]

```
fn f<a.., y: A..>(x: M T, ..; z: A, ..) -> (M T; w: A, ..) { s }
```

The first logical group `y: A` is generic (it may appear in types). The
group after the semicolon is the `needs` block; a permission there has a
mode. The result's logical group is the `gives` block, whose types may
mention the parameters, the result, and `final x` for each `&mut x`.

r[core.syntax.none]
The core has no methods, no interfaces, no operators with implicit
obligations, no holes, no implicit drop, no `while` or `for`, no `?`, no
implicit search for permissions, and no assignment to an initialized place.

## Contexts

r[core.ctx]
Checking uses four contexts.

| Context | Maps | Notes |
|---|---|---|
| `D` | Names to global declarations | Types, functions with signatures, logic declarations |
| `G` | Locals to a type and a *content* | The symbolic store |
| `L` | Logical variables to logical types | With usage: a permission variable is used at most once, a linear one exactly once |
| `J` | Join points and loops to their signatures | |

r[core.ctx.content]
The content of a place is one of:

```
c ::= t                 whole: t is a term of type Snap T describing the value
    | { f -> c, .. }    open: one content per field
    | _|_               moved-out
    | lent(M)           a parameter place held by & or &mut, with its own content beneath
```

A place is *whole* when its content is a term.

r[core.ctx.own]
A permission is always in exactly one of three homes: a variable in `L`, a
whole place in `G`, or an initialized cell of the heap. A whole place of
type `T` is the home of everything `Held<T>` lists
([types.logical.held](02-types.md)), and so is an initialized cell that
stores a `T`. Its content term
describes the value and grants nothing
([types.logical.snapshot.perm](02-types.md)); the permissions come from the
place being whole, not from the term. An open place is the home of nothing
itself: each of its whole fields is a home. A moved-out place is the home
of nothing. A permission moves between homes only by `take`, `put`, a call
that passes or returns it, and the loss of a place that `end` or `move`
accounts for.

r[core.ctx.own.cell]
The permission for a cell and what the cell's value holds are different
things in different homes. `PointsTo<T>(a, f)` is the right to reach the
cell at `a`; it is in `L` or in a place like any token. What the stored
value holds is in the cell. `init` moves it there from the value passed in;
`take` moves it out with the value returned; `abandon` moves it into the
`Held` returned. Splitting and joining fractions of `PointsTo` move
nothing: the stored value's holdings stay in the cell, and a fraction gives
`&` access to the value and so to what it holds. `move_range` moves each
cell's holdings to the cell it is copied to. The place that `cell_ref`,
`cell_mut`, `range_at` or `range_at_mut` yields is the cell.

A type is *plain* when a
value of it may be discarded with no action: a primitive, a pointer, or a
struct, enum, tuple or array of plain types that is not declared `!Discard`,
does not implement `Drop`, and contains no permission. A union is plain
only if every payload is. A type parameter is never plain.

r[core.ctx.drop]
`drop<T>(move p)` is a primitive that ends a whole value. It exists for a
type `T` that is `Discard` and not plain: for a type that implements
`Drop` it is the call elaboration describes
([elab.table](14-elaboration.md)), and for a type parameter not marked
`?Discard` it is a call of the drop function passed for that parameter. No
`drop` exists for a type declared `!Discard`, for a type that is linear at
this instantiation ([types.class.discard.param](02-types.md)), or for a
parameter marked `?Discard`. A value of such a type leaves a function only
by being moved: into a call, into a result, or apart by a pattern.

r[core.ctx.read]
The surface notion "the model or snapshot of `x` at this point" is the
content term of `x` in `G`. A proposition mentions content terms, never
places, so it is unaffected by later writes.

## Checking statements

The judgement is `D; J; G; L |- s : R`, read "statement `s` is well formed
and every path through it ends by returning `R`, jumping, or aborting."
Rules are given for the forms that carry the design.

r[core.check.move]

```
G(p) = t        T not Copy
----------------------------------------------
move p  has value t, and leaves  G[p -> _|_]
```

Moving a field of a whole struct place requires `unpack` first.

r[core.check.copy]

```
G(p) = t        T is Copy
----------------------------------------------
copy p  has value t, and leaves G unchanged
```

r[core.check.assign]

```
G(p) = _|_      r has type T and value t under G, L, leaving G1, L1
D; J; G1[p -> t]; L1 |- s : R
----------------------------------------------
D; J; G; L |- p := r; s : R
```

Assignment never drops. Elaboration writes the drop of an old value before
it.

r[core.check.unpack]

```
G(p) = t        p : S<..>  with fields f1: T1, .., fn: Tn
----------------------------------------------
unpack p   leaves  G[p -> { fi -> t.fi }]
```

For a struct with dependent fields, the type of field `fi` in the open
place is `Ti` with each sibling `fj` replaced by `t.fj`: the values at the
moment of opening. Writing a sibling afterwards does not change it.

`unpack` divides what the place held among its fields: afterwards each
field is whole and is the home of its own part of `Held<S>`. Nothing enters
or leaves `L`.

r[core.check.take]

```
G(p) = t        p : A,  A a permission type or a logical type that contains one
k fresh
----------------------------------------------
take k := p   leaves  G[p -> _|_]  and  L, k : A        the snapshot of k is t
```

r[core.check.put]

```
G(p) = _|_      L(k) = A        p : A', and A equals A' given the proofs in scope
----------------------------------------------
put p := k   leaves  G[p -> the snapshot of k]  and  L without k
```

`take` and `put` are the only ways a permission moves between a place and
`L`. A place whose type is a permission type is never the operand of `move`
or the target of `:=`.

r[core.check.pack]

```
G(p) = { fi -> ti }     no ti is _|_
for each field fi: its content's type equals Ti[fj := tj], given proofs t..
----------------------------------------------
pack p using (t..)   leaves  G[p -> S { fi = ti }]
```

`pack` gathers the fields' holdings back into the place. It is the inverse
of `unpack`, so opening a struct, taking a token out, putting it back and
packing leaves exactly the permissions there were at the start.

`pack` is the only place where the index equalities of
[perm.index-eq](08-permissions.md) are checked for fields. A stale field is
a `pack` whose equalities have no proof.

r[core.check.call]
For a call `p0 := f<..>(args; ts) -> (xs)`:

- Each `val` argument is a move or copy as above.
- Each `&p` argument needs `G(p)` whole, with term `t`. `G` is unchanged.
- Each `&mut p` argument needs `G(p)` whole, with term `t`. After the call,
  `G(p)` is a fresh logical variable `v` of type `Snap T`.
- No two arguments overlap unless both are `&`.
- Each proof in the `needs` arguments is a term, checked by the kernel
  against the declared type with parameters replaced by argument terms.
- Each permission in the `needs` arguments is checked as in
  [core.check.step](#checking-statements), not by the kernel: its type must
  equal the declared type given the proofs in scope. A variable passed by
  value is removed from `L`. A variable or a whole place passed by `&` is
  unchanged. One passed by `&mut` is given a fresh snapshot afterwards.
- The `gives` entries are added to `L` under the names `xs`, with
  parameters replaced by argument terms, each `final x` replaced by the
  fresh variable for that argument, and the result replaced by the new
  content of `p0`.

r[core.check.accessor]
An accessor call in place position, `g(args; ts)`, is checked as a call. The
place it yields has the accessor's result type and a fresh content variable
constrained by the accessor's `gives`. The arguments stay borrowed until
the access ends: at the end of the enclosing statement, or, where the place
is bound by an alias, at the end of the alias's block and at each earlier
exit from it. If the result mode is `&mut`, then at that point each
`final e` in the `gives` block is the yielded place's content.

r[core.check.accessor.pass]
An exit that returns the yielded place as the result of the enclosing
accessor does not end the access. The place's final content is not its
content at the exit: it is the enclosing result's `final`, which the
enclosing function's `gives` block is checked against symbolically. The
obligation to settle it passes to the caller, where the access ends by the
rule above.

r[core.check.alias]
An alias of a place that is not an accessor call is a path fixed at the
binding: each index in it is an immutable temporary that elaboration
evaluated there, so a later change to the variables the index was computed
from does not change the place. `G` is unchanged and the name stands for
that path. The surface rules that the
overlapping places are unused while it lasts are checked by elaboration and
are not needed for the soundness of the core.

r[core.check.case]

```
G(p) = t        p : enum with variants V1..Vk
for each i:  D; J; G[p@Vi -> ti.payload]; L, h: @(t === Vi(..)) |- si : R
----------------------------------------------
D; J; G; L |- case M p of { Vi => si } : R
```

By value, the scrutinee operand is moved only in arms that bind a payload
field by value.

r[core.check.select]

```
G(p) = t        p : union        L |- t' : @(t === V(..))
----------------------------------------------
select p as V using t'   makes  p@V  usable in the rest of the statement
```

There is no `case` on a union: a union has no tag to branch on.

r[core.check.join]
A join point `join J[x1 -> v1, ..](y: A, ..) = s1 in s2` declares, for each
place its predecessors may have written, a logical variable naming that
place's content at the join, and then its logical parameters, whose types
may mention those variables. `s1` is checked with every listed place whole
at its variable and every other place as at the `join` statement. A
`jump J(t..)` requires each listed place to be whole, binds its variable to
the place's current content, and checks `t..` against the parameter types.
The states of all places must agree across the jumps to one join point:
this is [values.open.join](03-values-and-places.md).

r[core.check.loop]
A loop is a join point that its own body may jump to. On entry and at each
`continue L(t..)`, the listed places are whole and the arguments are checked
against the parameter types at the places' current contents. The body is
checked with fresh variables for the listed places and with the parameters
in `L`. Nothing else about a listed place is known at the top of the body.
The loop's exit is a join point with its own signature. `break L(t..)`
requires the exit's listed places to be whole, binds their variables to the
current contents, and checks `t..` against the exit's parameter types. The
statement after the loop is checked knowing only the exit's parameters. A
fact that holds at one `break` and not at another is not available after
the loop unless every `break` passes it.

r[core.check.step]
For `step x.. := g<..>(a..); s`: a permission argument passed by value is
a variable in `L` and is removed from it. One passed by `&` is a variable
in `L` or a whole place, and is unchanged. One passed by `&mut` is a
variable in `L`, replaced by a fresh variable of the type the step gives
back, or a whole place, whose content becomes a fresh term. A permission in
a place is passed by value only after `take`. The pure arguments are
checked by the kernel. Each result is
bound to a fresh variable `x`: a permission result enters `L` as a
permission, and a logical-value result enters as a variable about which
only the step's `gives` propositions are known. A step is never unfolded
and two steps are never identified.

r[core.check.accessor-def]
In the definition of a function whose result has mode `&` or `&mut`, the
returned place must be rooted as [fn.accessor.origin](04-functions.md)
requires: in a parameter held by `&` or `&mut`, in the result of an accessor
call so rooted, or in storage reached through a permission held by `&` or
`&mut`. A `&mut` result needs a `&mut` root. A local, including a by-value
parameter, is not a root.

r[core.check.return]
`return (o; t..)` requires every `&mut` parameter place to be whole, every
local, including each parameter taken by value, to be moved-out or plain,
every linear variable
in `L` to be used, and `t..` to check against the `gives` block with each
`final x` replaced by the current content of `x`.

r[core.check.drop-def]
The `drop` method of a `Drop` implementation is written with `&mut self`
and checked as a function that takes `self` by value. At each return the
place `self` is open or whole; elaboration then drops every field that is
still whole, in declaration order, and a field of a linear type must
already be moved-out. The return rule for `&mut` parameters does not apply
to `self` here. An open place whose every field is moved-out is
moved-out.

r[core.check.end]
`end x` requires `G(x)` to be moved-out, or `x` to be plain.

r[core.check.prim]
Each primitive operation has a signature in `D` like a function. A proved
operation has a proof parameter (`div(o1, o2; t)` with `t : @(o2 !== 0)`). A
checked operation has none and may abort (`add(o1, o2)`); its result's
content is the mathematical result.

r[core.check.foreign]
The core checker validates every defined C-ABI function against the
conservative entry rules before erasure, including functions never called
by the program. It checks complete input and result types, by-value modes,
absence of logical parameters and nonempty `needs`, and that `gives`
contains only pure propositions. A foreign entry has a checked body;
imported trusted declarations are separate. Erasure preserves the entry
classification. Header publication, published alias targets, export names
and unused type representation requests are checked by the backend, not
by the core checker. The backend has access to the complete type properties
needed for these checks; erased fields cannot make a type eligible.

r[core.check.closure]
A closure is checked as a function body in the context where it appears. It
may mention enclosing places; each one it mentions is treated as an
argument of the call the closure is passed to, with the mode of its use. A
closure value may only be an argument of a call or be called.

## Run-time semantics

r[core.dyn.state]
A machine state is a heap, a stack of frames, and a statement. The heap maps
block identifiers to blocks; a block is a sequence of cells; a cell holds a
primitive value, a pointer (a block identifier and an offset), or nothing.
A local is a block. A frame maps locals to block identifiers.

r[core.dyn.erasure]
Logical terms, logical fields, `let` of logical values, `unpack`, `pack`,
`select`, and the logical parameters of join points, loops, calls and
returns have no run-time effect. The erased program is the program run.

r[core.dyn.steps]
The remaining forms step as follows.

| Form | Step |
|---|---|
| `var x: T` | Allocate a block of the size of `T`, all cells empty |
| `p := r` | Evaluate `r`; store the result's cells at `p` |
| `move p`, `copy p` | Read the cells at `p`. Neither changes the heap |
| `case` | Read the tag cell and continue with the matching arm |
| `jump`, `continue`, `break` | Transfer control |
| A call | Push a frame; bind `val` parameters to fresh blocks holding the argument values and `&`/`&mut` parameters to the argument places' addresses |
| An accessor call | As a call; the result is an address |
| `return` | Pop the frame; deliver the result |
| `end x` | Free the block of `x` |
| A checked primitive | Compute; on overflow, go to the abort state |
| `abort` | Go to the abort state |

r[core.dyn.stuck]
A state is *stuck* when no step applies and it is neither a return from the
entry function nor the abort state. Reading an empty cell, addressing
outside a block, using a freed block, and branching on a value that is not
a tag are stuck. Stuck states are Proverb's undefined behaviour.

## Ghost state

r[core.ghost]
To state soundness the semantics is extended with a ledger that maps each
location to the join of all token values that exist for it. The token rules
of [perm.rules](08-permissions.md) are its only transitions. The ledger is
not part of the run-time state.

r[core.ghost.homes]
The tokens that exist are exactly those in the homes of
[core.ctx.own](#contexts), over all frames and all initialized cells, each
counted once. The ledger's heap value records, for each initialized cell,
what its stored value holds. Checking
preserves this: `unpack`, `pack`, `take` and `put` move tokens between
homes without creating or losing any.

r[core.ghost.heap]
One location holds the heap resource. Its ledger value determines, for each
allocated cell, the cell's content and whether its block is live. The
*heap agreement* invariant says the ledger's heap value and the machine's
heap agree on every allocated cell.

## Soundness

r[core.sound.statement]
**Soundness.** Suppose every function in `D` checks, and every trusted
primitive and trusted C declaration satisfies its contract in the extended
semantics. Then, from a state in which the ledger is valid and agrees with
the heap:

1. *No undefined behaviour.* Execution never reaches a stuck state. It
   runs forever, aborts, or returns.
2. *Contracts hold.* When a call returns, its `gives` block holds of the
   resulting state.
3. *The invariants are preserved.* The ledger stays valid and stays in
   agreement with the heap.
4. *Erasure.* The erased program takes the same run-time steps.

r[core.sound.trusted]
The proof obligations for the trusted parts are separate and finite: each
of the token rules preserves validity; each memory primitive of
[mem.trusted](09-memory.md) preserves heap agreement and satisfies its
contract; each lifetime rule of [life.rules](10-lifetimes.md) is derivable
in a model of lifetimes over the ledger.

r[core.sound.kernel]
Soundness depends on the kernel only through `L |- t : A`. Holes,
procedures and stored proofs produce terms that the kernel checks; none is
trusted. Resource steps are checked by `core.check.step`, and the only
steps whose effect is assumed are the token rules and the trusted
primitives.
