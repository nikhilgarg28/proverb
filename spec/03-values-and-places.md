# 3. Values and places

## Modes

r[values.modes]
There are three modes.

| Written | Meaning |
|---|---|
| (unmarked) | By value: the value is moved, or copied if its type is `Copy` |
| `&` | A read-only borrow of a place |
| `&mut` | An exclusive borrow of a place |

r[values.modes.meaning]
The modes are passing conventions. `f(&mut x)` means that the value of `x`
goes in and a value comes back to the same place, and nothing else can
touch `x` in between. `f(&x)` means the same with the promise that what
comes back is what went in; because of that promise, any number of `&`
accesses may overlap, the place need not be mutable, and every fact about
`x` still holds afterwards. Whether a pointer or a copy is passed is not
observable.

r[values.modes.where]
The same three modes are used for parameters, for arguments at call sites,
for results, for closure captures, for a `match` scrutinee, and for
permissions in a `needs` block.

r[values.modes.syntax]
In a declaration the mode is written before the type: `xs: &[u32]`,
`v: &mut Vec<T>`, `-> &T`. A receiver is `self`, `&self` or `&mut self`, or has a type as
[fn.method.receiver](04-functions.md) allows.
`&T` and `&mut T` are annotations of a parameter or a result. They are not
types: they cannot appear inside another type or as the type of a local or
a field.

r[values.modes.call-site]
An argument is marked with the mode of its parameter: `f(x, &y, &mut z)`.
A receiver in a dot call takes no marker, as in `v.push(x)`.

r[values.modes.operators]
The comparison operators take both operands by `&`. The arithmetic
operators take operands by value: a `Copy` operand is copied, otherwise
ownership moves. Retaining a non-`Copy` operand requires an explicit clone
where available or a separately declared borrowing operation. This does
not introduce new overloaded operators or implicit cloning.

r[values.modes.bare]
A bare variable in expression position always denotes its value, moved or
copied.

## References are second-class

r[values.second-class]
A borrow is not a value. `&x` and `&mut x` may be passed as arguments,
returned by accessors, and given a name for the rest of a block
([values.alias](#naming-a-place)). They cannot be stored in a field or a
collection, and no expression has a borrow as its value. No type contains
a reference.

r[values.second-class.consequence]
There is therefore no `Option<&T>`, no iterator whose items are
references, and no struct holding a closure. First-class references are a
library (chapter 10).

## Places

r[values.place]
A place is a local variable, a field of a place, an element of an array or
slice place, the place an accessor yields, or a tuple of places.

r[values.place.fresh]
In runtime code, field names may follow a value that is not a place, such as
a call or `e?`. The value goes into a local `t` that the program does not
name, the field path is read from `t` in one step, as `t.f` or `t.f.g`, and
`t` then goes out of scope at once. The result is a value and not a place:
it is not assigned, or borrowed by a written `&` or `&mut`.

r[values.place.fresh.rest]
`t` goes out of scope under the rules for any local (`values.open.owned`).
So the read is an error if a linear field is left in `t`, if the type of `t`
is declared `!Discard`, or if that type implements `Drop` and the read moves
a field out.

r[values.place.fresh.known]
What evaluating the value proves, and the permissions it gives, enter the
scope unnamed, as those of a call standing in place of the whole read do.
The read is the outermost operation, so `#` does not name them
([fn.contract.explicit](04-functions.md)). A field whose type mentions
another field of its struct cannot be read this way, since that other field
has no name here.

r[values.place.tuple]
A tuple of places is a place: `(&mut x, &mut y)` may be passed where one
place of tuple type is expected. Its components retain their origins,
fixed extents and modes. The logical effect is to lend the parts together
and restore them when access ends; this does not require moving or copying
their runtime storage into a temporary tuple. Exclusivity holds throughout
the access; an opened parent is inaccessible until its dependent invariants
are restored before access to the parent resumes.

## Exclusivity

r[values.exclusive]
During a `&mut` access to a place, no other access to that place or any part
of it is allowed. During a `&` access, no `&mut` access is.

r[values.exclusive.extent]
An access lasts as long as the call it is an argument to, the accessor
access it belongs to, or the alias that names it. A read of a `Copy` value ends with its expression, so
`v.push(v.len())` is accepted.

Evaluate arguments from left to right, counting a method receiver as
the first argument. When an argument borrows a
place, fix the place then, including the values of its indices. All
`&` and `&mut` argument accesses begin together at call entry. Reads
of `Copy` values and moves in other arguments have finished by then.
At entry each borrowed place must be whole and available, and the
accesses must satisfy `values.exclusive`. The callee and its contract
see the values in those places at entry, including writes by later
arguments.

An accessor used to select an argument place runs when evaluation
reaches it. Its own arguments are borrowed from that inner call until
the outer call returns. Thus a mutable accessor on `p` in the first
argument excludes a read of `p.b` in the second, even if the accessor
returns only `p.a`. A lending block around a call still holds its owner while
evaluating all arguments (`elab.receiver.order`).

r[values.exclusive.fields]
Accesses to distinct fields of one struct do not conflict.

r[values.exclusive.elements]
Two `&mut` accesses to elements of one built-in slice or array are allowed
when their indices are proved different. The obligation is discharged as a
hole. For any other type, indexing is an accessor that borrows the whole
receiver.

r[values.element.move]
An element of a built-in array or slice is never moved out. It is copied if
its type is `Copy`, borrowed, named by an alias, or exchanged by a function
that takes it by `&mut`, as `replace` and `swap` do. `v[i] = e;` puts `e`
in its place and then drops the old value, since an element never lacks a
value (proposed, RFC 0067); that is an error if the old value is linear, as
for a field ([values.open.assign](#open-and-whole)).

```
let a = names[0];                        // reject: values.element.move (String is not Copy)
let a = replace(&mut names[0], blank);   // accept
```

## Open and whole

r[values.open]
Every struct place is, at each program point, either *whole* or *open*. A
whole place has every field initialized and is usable as a value of its
type. In an open place the checker tracks each field as a place of its own,
initialized or moved-out.

r[values.open.move]
Moving a field out of a place opens the place and leaves the field
moved-out. At run time this is a bitwise copy; there is no flag.

r[values.open.use]
While a place is open, each initialized field may be used on its own.

r[values.open.assign]
Assigning to a moved-out field initializes it. Assigning to an initialized
field puts the new value in its place and then drops the old one, as every
assignment does ([mach.assign](82-proposed-machine-model.md)); that is an
error if the old value is linear.

r[values.open.close]
Using a place as a whole closes it: passing it, borrowing it, calling a
method on it, returning it, or dropping it. Closing is implicit and requires
every field to be initialized.

r[values.open.borrowed]
A place held by `&mut` must be whole when the borrow ends.

r[values.open.owned]
An owned place may go out of scope open. Its initialized fields are dropped
one by one. If its type implements `Drop`, going out of scope is a use of
the whole, and the place must be whole. A place declared `!Discard` still
has its enclosing obligation: opening it does not consume it, even when
all fields are plain, moved out or absent. Explicit by-value destructuring
where its fields are visible consumes that obligation; each field retains
its own obligations. Moving or returning the whole transfers the obligation.

r[values.open.dependent]
For a struct with dependent fields, opening binds each field with its type
fixed at that moment: indices that mention sibling fields refer to the
values those fields had when the place opened. Two things open such a place
besides a move: assigning a field that another field's type mentions, and
taking a `&mut` borrow of such a field. Closing checks each field against its
declared type under the current values of its siblings. Index mismatches
become equality obligations ([perm.index-eq](08-permissions.md)). A field
that fails this check is reported as *stale*.

```
self.len = n + 1;        // opens self: init and spare mention len
self.init = grown;       // checked against Range<T>(buf.addr, 0, len, 1) at the new len
self.spare = rest;       // self is whole again
```

r[values.open.join]
Where control-flow paths meet, a place must be in the same state on each,
except that an owned plain local with no outstanding borrow may arrive
whole, partly moved, or moved-out. If its arriving shapes differ, the
whole local is unavailable after the merge. A read, borrow or by-value use
requires initialization on every reaching path. The local may be ended
under the ordinary rules, and a mutable local may be reinitialized by
assigning a whole value. Where the shapes agree, the local retains the
common shape under the ordinary join rules. An owned local that is not plain, with no outstanding
borrow, may also be whole on some paths and moved-out on others: each
path that has it whole drops it at its end, before the paths meet, and it
is unavailable after the merge.

At the same merges, this path-end drop also applies to a whole field
of an owned struct or tuple that may be opened, including a nested
field. Drop only the parts whole on this path and moved out on another.
Visit them in declaration order within each local, descending into each
product before its next sibling. Other fields retain their common state.
Every such drop must be permitted there, with its permissions available
and no conflicting borrow. A remaining linear field cannot be discarded.
Every `break` and implicit exit to the same loop exit merges this way,
as do normal completion and early exits from a `try` block. Entry, a
back edge and `continue` must still satisfy the loop head. Other nonplain
places and borrowed places, including fields behind `&mut`, still
require agreement. There are no run-time drop flags.

r[values.open.enum]
An enum place has no open state. A payload leaves an enum only through a
by-value `match`.

r[values.open.sound]
An open place is never observed: a failure aborts without unwinding, a `&mut`
borrow is exclusive, and by `values.open.close` no callee receives one.

## Match

r[values.match.modes]
A `match` scrutinee has a mode. By value, the arm's bindings are moved out.
With `&` or `&mut`, the arm's bindings are borrows that last for the arm.

r[values.match.move]
In a by-value match on an owned struct or tuple place, a part covered by
`_` or `..` stays in its original place. Binding another field by value
may move that field and leave the place open. An ignored field remains
available in the arm and is dropped when its place ends, if still there.
At the match's continuation, the ordinary [join rules](#open-and-whole)
determine which parts remain available. The same rules apply through
nested struct and tuple patterns. The restrictions on moving fields of a
type with its own `Drop` and on ignored linear parts still apply.

For a temporary struct or tuple scrutinee, the ignored parts remain in
the temporary. When the match exits, ordinary cleanup drops any parts
left in that temporary before the enclosing computation continues.

In a by-value match whose scrutinee is an enum, if any arm moves out
a payload field or binds a payload field of a `!Discard` enum whose
payload fields are all plain, every arm that names a variant takes the
enum apart and consumes it. An arm with only `_` or a name for the
whole value keeps the enum whole. If no arm moves or binds such a
field, the enum stays in place with one exception. A by-value match
of a payload-free `!Discard` enum consumes it before the selected arm
body runs if every variant is named by an unguarded arm.
An irrefutable `let` naming the sole variant also
consumes it. A wildcard names no variant. A borrowed match leaves
the obligation with the owner. An arm that takes an enum variant
apart drops the unbound payload when the arm ends.

r[values.match.assign]
In an arm of a `match &mut` whose pattern binds no names, the whole
scrutinee may be assigned under the ordinary assignment and ownership
rules. `_` binds no name. A named pattern borrow lasts for the whole arm,
even if unused; it prevents replacing the borrowed whole. Assignment must
lawfully dispose of the old value and restore dependent fields. Facts
about the old variant remain facts about the old version.

r[values.match.place]
A `match` with a `&` or `&mut` scrutinee is a place expression when every
arm that does not diverge is a place expression.

```
fn top(&self) -> (e: &T)
    needs(@(self.len() > 0))
{
    match &self.head {
        Some(b) => (*b).elem,
        None => unreachable(_),
    }
}
```

## Drop

r[values.drop]
When an owned, whole value of a type that is not `Copy` and not linear goes
out of scope, it is dropped: if its type implements `Drop`, its `drop`
method runs, and then its fields are dropped in declaration order. Locals
are dropped newest first.

When a successful pattern takes an owned enum apart, its bindings
end as locals. Then drop the remaining ignored fields in declaration
order, visiting a nested field before the next sibling of its parent.
Fields covered by `..` count as ignored. A name such as `_b` binds.
Skip values already moved away. This order applies on every exit from
the binding scope, including early exits, and also to successful
`if let`, `while let` and `let … else` patterns.

r[values.drop.trait]
`trait Drop { fn drop(&mut self); }`

r[values.drop.fields-out]
Inside `drop`, `self` need not be whole at the end. Fields still initialized
are dropped in declaration order; fields moved out are not.

r[values.drop.discharges]
A type that implements `Drop` is `Discard`, whatever its fields are. Its
`drop` must consume every linear field. A type declared `!Discard` cannot
implement `Drop`: its values never go out of scope implicitly, so the
method would never run.

r[values.drop.union]
A union value cannot be dropped implicitly unless its variant is known at
that point, or dropping does nothing in every variant
([ops.union](06-operations.md)).

## Naming a place

r[values.alias]
`let x = &p;` and `let x = &mut p;` bind `x` as an *alias* of the place `p`.
The place expression is evaluated once, at the binding: an index in it is
fixed then, whatever happens later to the variables it was computed from. From the binding to the end of the
enclosing block, `x` is used as a parameter of that mode is used inside a
function: it is read, its methods are called, it is passed on as `&x` or
`&mut x`, and through a `&mut` alias it and its parts are assigned.

```
let s = &mut v[1..];
s.sort();
s.reverse();
```

r[values.alias.meaning]
The rest of the block behaves as the body of a function that takes `p` by
that mode, called where the binding stands. Every rule for an alias is the
rule for an argument held for the duration of a call.

r[values.alias.extent]
An alias lasts to the end of the enclosing block. It is not ended earlier
and its extent is not inferred. A shorter extent is written by opening a
block.

r[values.alias.exclusive]
While a `&mut` alias lasts, no place that overlaps `p` is used except
through the alias, in runtime code or in logical code. A snapshot or model
captured before the binding remains usable. While a `&` alias lasts,
overlapping places may be read and not written.

```
let s = &mut v[1..];
v.push(0);                      // reject: v overlaps s
```

r[values.alias.whole]
The place of a `&mut` alias is whole when the block ends and at every
earlier exit from it ([values.open.borrowed](#open-and-whole)).

r[values.alias.fixed]
An alias names one place for its whole extent. `x = e;` assigns through a
`&mut` alias. Nothing makes `x` name another place.

```
let cur = &mut list.head;
cur = &mut cur.next;            // reject: not an expression, and an alias is fixed
```

r[values.alias.not-value]
An alias has the type of its place and a mode. It has no type that can be
written in a field, a parameter, a result or a generic argument. Where a
value is wanted, `x` reads or moves the value at the place, as a parameter
does.

r[values.alias.result]
An alias may be the result expression of an accessor body when its place
is rooted as [fn.accessor.origin](04-functions.md) requires. Returning it
does not end the access: the caller goes on using the place, and what the
accessor's `gives` block says of `final` is settled when the caller's
access ends.

```
fn first_mut(v: &mut Vec<u32>) -> (e: &mut u32)
    needs(@(v.len() > 0))
    gives(@(e === v[0]), @(final!(v) === v.update(0, final!(e))))
{
    let e = &mut v[0];
    e
}
first_mut(&mut v) = 7;          // the caller's write is the final value of e
```

r[values.alias.tuple]
Where `p` is a tuple of places, a tuple pattern names its components as
aliases: `let (a, b) = &mut v.split_at_mut(k);`. It does not move their
contents or make references into values. An accessor invocation has one
parent hold for all results; ending one component's use does not release
that parent. The lexical extent and checked restoration requirements of
[fn.accessor.restore](04-functions.md) apply to the entire group.

r[values.alias.dependent]
Binding a `&mut` alias of a field that a sibling's type mentions opens the
struct, as assigning or borrowing that field does
([values.open.dependent](#open-and-whole)).

## Constants

r[const.item]
`const NAME: T = e;` declares a constant in a module. `T` is plain data: an
integer, `bool`, a float, or an array, tuple, struct or enum of plain data.

r[const.expr]
The initializer is built from literals, other constants, the arithmetic,
comparison, bit and conversion operators on integers and `bool`,
`size_of` and `align_of`, and array, tuple, struct and enum literals of
such expressions. It calls no function and has no control flow. A float
constant is a literal.

r[const.eval]
The initializer is evaluated when the program is compiled, with the meaning
it would have at run time. An operation that would abort there, such as an
overflow, a division by zero or a conversion out of range, is a compile
error.

r[const.use]
A constant is used in three ways. In runtime code it is a value; a use
copies it, and the data is read-only in the compiled program. As a const
argument or an array length it is that integer. In logical code it is its
model, and its value is known: evaluation sees through it.

```
const BLOCK: usize = 4096;
const MASK: usize = BLOCK - 1;
const PRIMES: [u32; 4] = [2, 3, 5, 7];

fn round_up(n: usize) -> (r: usize)
    needs(@(n <= 1 << 40))
    gives(@(r % BLOCK === 0 && r >= n))
{ (n + MASK) / BLOCK * BLOCK }
```

## Statics

r[static.item]
`static NAME: T = e;` declares a place that exists once, at one address,
for the whole run of the program. `e` is a constant expression
([const.expr](#constants)). A static may be `pub`.

r[static.read]
A static is read anywhere, with no permission. It is never written. It may
be the root of an accessor's result.

r[static.class]
The type of a static implements `Discard`. So a static holds no permission
and no linear value. A static is never dropped; a destructor of its type
does not run.

r[static.no-startup]
No code runs before `main`. Whatever a module must set up is done by a
function that the program calls.

r[static.mut]
`static mut NAME: T = e;` declares storage for a `T` that may be written.
The storage is reached only with the memory permission for its address
([mem.cell](09-memory.md)), which is held by the static until acquired.

```
static mut POOL: [u8; 4096] = [0; 4096];

impl static mut NAME: T {                          // what every static mut provides
    fn acquire(&self) -> (r: Option<Ptr<T>>)
        gives(PointsTo<T>(base(r), 1) if r.is_some());
    fn release(&self, p: Ptr<T>)
        needs(PointsTo<T>(p.addr, 1), @(p.addr === NAME.addr));
}
```

r[static.mut.acquire]
`NAME.acquire()` returns the address and gives the full permission if the
permission is with the static, and returns `None` if it has been acquired
and not released. The value in the storage is a value of type `T`; nothing
more is known about it.

r[static.mut.release]
`NAME.release(p)` returns the permission to the static. The storage holds
a value of type `T` at that point, as the permission says.

r[static.mut.model]
*(informative)* A `static mut` stands for a static that holds a trusted
library cell, `static NAME: Slot<T> = Slot::new(e);`, with `acquire` and
`release` as the cell's methods. That form needs a function called in a
constant expression, which the language does not have
([deferred](12-deferred.md)). A cell that is written once and then read
anywhere without a permission, `Once<T>`, is the same kind of type and
waits on the same.

```
fn init() -> Option<Arena> {
    let p = POOL.acquire()?;
    Some(Arena::over(p))                   // takes the permission; its deinit releases it
}
```

## Locals

r[values.local]
`let x = e;` binds an immutable local. `let mut x = e;` binds one that may be
assigned and borrowed by `&mut`. `let x;` and `let x: T;` declare a local
with no value: it is assigned before it is read, on every path, and only
once unless it is declared `mut`.

r[values.local.scope]
A `let` binding enters scope after its initializer. Its initializer and
earlier statements do not see the new binding, though they may see an
outer binding of the same name. Successive `let` statements may shadow
earlier locals. Shadowing creates a distinct binding and does not erase
the ownership or proof obligations of an earlier value.
